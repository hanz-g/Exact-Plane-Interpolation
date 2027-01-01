import EPIPaperICommonSymmetricSaturatedPointRanks

/-! The two global tests and the moving section on a single bundle. Each direction may use a smaller neighbourhood of Q -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

open Branch EPI.MovingZero
open scoped Polynomial
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {I I₀ : X.IdealSheafData} {u₀ : ℕ → ℕ}
variable (τ : AtTrace (K:=K) I₀ K)
  (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
  (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L.obj U)
attribute [local instance] openAlgebra

open EPIPaperI.ActualInitialWeightIdeals Module
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)


open Filter
variable (I : X.IdealSheafData) (e : LineFrame D.obj U)
variable (R : PowerSeries K → PowerSeries K → Submodule K (Binary K) → K → Prop)


def pencilAt (e : LineFrame D.obj U) (u₀ : ℕ → ℕ) (a₀ : ℕ)
    (W₁ : Submodule K Γ(symPow V (a₀-1) ⊗ (D.obj ⊗ L.obj),⊤)) (y : K) : Prop :=
  ∃ (M' : InvertibleSheaf X) (j' : D.obj ⟶ V) (q' : V ⟶ M'.obj) (z' : j' ≫ q' = 0),
    (ShortComplex.mk _ _ z').ShortExact ∧
    actualSaturatedWeightedSections (K:=K) j' q' I u₀ (a₀-1) (D.obj ⊗ L.obj) ≤ W₁ ∧
    ∃ (O : X.Opens) (f : O ⟶ U) (g : IsAffineOpen O) (c : Pair V O)
      (hO : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ O),
      SameAtPole τ b hO c f ∧
      ∃ (r : Γ(X,O)) (γ : PowerSeries K), PowerSeries.constantCoeff (τ.read hO r) = y ∧
        j'.app O (e.restrict f).section₀ = c true - r • c false ∧ IsUnit γ ∧
        ∀ᶠ t in cofinite, R γ (τ.read hO r)
          ((actualSaturatedWeightedSections (K:=K) j' q' I u₀ a₀ L.obj).map
            (actualNativeFormalBinary τ hO g c (l.restrict f) a₀)) t

def nativePencil (c : (centre K ≫ τ.g).ker.IsEffectiveCartier) (p₀ q₀ a₀ c₀ d : ℕ) : Prop :=
  let D := withPole c
  let u₀ := order q₀ p₀ a₀ c₀
  ∃ (V : X.Modules) (_ : V.IsQuasicoherent) (M : InvertibleSheaf X)
    (j : D.obj ⟶ V) (q : V ⟶ M.obj) (z : j ≫ q = 0),
    (ShortComplex.mk _ _ z).ShortExact ∧
    weighted j q I u₀ (a₀-1) L.obj = ⊥ ∧
    let W₁ := actualSaturatedWeightedSections (K:=K) j q I u₀ (a₀-1) (D.obj ⊗ L.obj)
    finrank K W₁ + d ≤ a₀ ∧
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (b : Pair V U) (e : LineFrame D.obj U)
      (l : LineFrame L.obj U), τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U ∧
      ∀ᶠ y in cofinite, pencilAt τ b l I R e u₀ a₀ W₁ y

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
