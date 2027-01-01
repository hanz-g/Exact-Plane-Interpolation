import EPIPaperICommonSymmetricSaturatedRestriction

/-! A moving basis may vary to all positive orders. Only its reduction at Q is fixed -/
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

variable (hO : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ O)
  (g : IsAffineOpen O) (c : Pair V O) (f : O ⟶ U)
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)


omit [V.IsQuasicoherent] in
def SameAtPole : Prop :=
  ∀ i j, PowerSeries.constantCoeff (τ.read hO (c.repr (shrink V f (b i) - c i) j)) = 0

omit [V.IsQuasicoherent] in
theorem sameAtPole_eval
    {R : Type u} [CommRing R] [Algebra Γ(X,O) R]
    (x : R) (u v : (sectionsFunctor O).obj V)
    (d : ∀ k, algebraMap Γ(X,O) R (c.repr (u-v) k) = 0) :
    substPair c 1 x (SymmetricAlgebra.ι _ _ u) =
      substPair c 1 x (SymmetricAlgebra.ι _ _ v) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,← c.sum_repr (u-v)]
  rw [map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [_root_.map_smul,Algebra.smul_def,map_mul,AlgHom.commutes,d,zero_mul]

theorem same_fibre (p : SameAtPole τ b hO c f)
    (l' : LineFrame T U) (s : Γ(symPow V m ⊗ T,⊤)) :
    Binary.fibre (actualNativeFormalBinary τ hO g c (l'.restrict f) m s) =
      Binary.fibre (actualNativeFormalBinary τ hQ h b l' m s) := by
  let := (poleMap τ hO).toAlgebra
  have w (i : Bool) : substPair c 1 (Polynomial.X : Polynomial K)
      (SymmetricAlgebra.ι _ _ (shrink V f (b i))) = if i then Polynomial.X else 1 := by
    rw [sameAtPole_eval c _ _ (c i),substPair_basis]
    intro k
    exact (congrArg Polynomial.C (p i k)).trans (map_zero _)
  have y := substPair_transport _ b c 1 (Polynomial.X : Polynomial K) _ _
    (write_smaller h b g c f l' s)
  rw [w,w] at y
  rw [native_fibre,native_fibre,← poleMap_comp τ hQ hO f]
  exact y

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
