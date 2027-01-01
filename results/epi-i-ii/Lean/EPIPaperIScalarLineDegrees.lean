import EPIPaperIScalarFaithful
import EPIPaperICommonPointed
import EPIPaperICommonTopClass

/-! All scalar components have the same Euler degree, so each contributes exactly m-x columns. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}

open CurveEuler (HasGenus)
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
attribute [local instance] openAlgebra
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    {s : Copies.SpecOf K ⟶ X}
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    {x : ℤ} (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1) (hL : L.eulerDegree K = -x)
    (e : 0 < (m:ℤ)-x)
open Module


include hP hM hL in
theorem scalar_degree (i : Fin (m+1)) : (scalarLine P M L m i).eulerDegree K = (m:ℤ)-x := by
  rw [← LineBundleClass.eulerDegree_mk,scalar_class,
      LineBundleClass.eulerDegree_mul_of_smooth,LineBundleClass.eulerDegree_mul_of_smooth,
      class_pow,class_pow,LineBundleClass.eulerDegree_mk,LineBundleClass.eulerDegree_mk,
      LineBundleClass.eulerDegree_mk,hP,hM,hL]
  omega

include b h hP hM hL e in
theorem scalar_rank (i : Fin (m+1)) :
    (finrank K Γ((scalarLine P M L m i).obj,⊤) : ℤ) = (m:ℤ)-x := by
  have w := line_rank b h _ (scalar_degree hP hM hL i) (by omega)
  omega

include b h hP hM hL e in
theorem all_scalar_rank : (finrank K (scalarSections P M L m) : ℤ) = (m+1:ℤ)*(m-x) := by
  have u := scalar_rank b h hP hM hL e
  have v : ∀ i : Fin (m+1), Module.Finite K Γ((scalarLine P M L m i).obj,⊤) :=
    fun i => Module.finite_of_finrank_pos (by have := u i; omega)
  unfold scalarSections
  rw [finrank_pi_fintype,Nat.cast_sum]
  simp only [u,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
