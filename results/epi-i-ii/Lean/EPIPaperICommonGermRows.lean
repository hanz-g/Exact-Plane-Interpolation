import EPIPaperICommonGermOrders

/-! Linear Taylor expansion of all binary coefficients in a single adapted frame. -/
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
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
  [V.IsQuasicoherent] {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
  (t : Branch.AtTrace (K:=K) I S) (B : Chart j π L.obj)
  (h : t.g (IsLocalRing.closedPoint (PowerSeries S)) ∈ B.domain)
attribute [local instance] openAlgebra


def germRows (t : Branch.AtTrace (K:=K) I S) (B : Chart j π L.obj)
    (h : t.g (IsLocalRing.closedPoint (PowerSeries S)) ∈ B.domain) (m : ℕ) :
    Γ(symPow V m ⊗ L.obj,⊤) →ₗ[K] (Fin (m+1) → PowerSeries S) where
  toFun x i := t.taylor h (coords B.affine B.pair B.twist x i)
  map_add' := by
    intro x y
    funext i
    simp only [coords,map_add,Pi.add_apply]
  map_smul' := by
    intro r x
    funext i
    change t.taylor h (coords _ _ _ (baseRingToGlobalSections K X r • x) i) = _
    rw [coords_smul]
    exact _root_.map_smul (t.taylor h) r (coords _ _ _ x i)

include h in
theorem germRows_injective [IsIntegral X] [QuasiSeparatedSpace X]
    (a : (ShortComplex.mk j π z).ShortExact) (m : ℕ) :
    Function.Injective (germRows t B h m) := by
  intro x y e
  have w : Nonempty B.domain := ⟨⟨_,h⟩⟩
  apply detects a L m B.domain.leTop w
  apply (localForm B.affine B.pair B.twist m).symm.injective
  funext i
  exact t.injective h (congrFun e i)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
