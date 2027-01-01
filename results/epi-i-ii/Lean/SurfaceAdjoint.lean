import EPIPaperICommonAdjointPrimeVanishing094

/-! All positive degrees and the section count for the two endpoint arguments
in Paper II. No assumption on the characteristic of the algebraically closed
field is made. The hypotheses on X and W are essential to the scope here. -/

namespace EPI.Incidence.Adjoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_surjective)
open EPI.Incidence.Coble.GeometricNef EPI.Incidence.SurfaceTrace
open scoped AlgebraicGeometry Classical
universe u

variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
  [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (P : Polarization K W) (R : EulerData K W)
  (B : LineBundleClass X)
  (nef : ∀ a : Additive (LineBundleClass X), a ∈ X.effectiveClasses →
    0 ≤ classIntersectionNumber K X a.toMul B)
  (big : 0 < classIntersectionNumber K X B B)

omit [IsAlgClosed K] in
include d nef big in
/-- A section of the inverse would give an effective class of negative B-degree. -/
theorem nef_big_inverse_empty : betti K B⁻¹ 0 = 0 := by
  by_contra n
  have h := nef _ (effective_of_sections K (Nat.pos_of_ne_zero n))
  change 0 ≤ classIntersectionNumber K X B⁻¹ B at h
  rw [classIntersectionNumber_inv_left K d.le] at h
  omega

include d P R nef big in
theorem nef_big_adjoint_top : betti K (W * B) 2 = 0 := by
  rw [top_rank d P R, mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  exact nef_big_inverse_empty d B nef big

include d P R nef big in
/-- Both nontrivial positive degrees, and the higher degrees by dimension. -/
theorem nef_big_adjoint_positive (i : ℕ) (hi : 0 < i) : betti K (W * B) i = 0 := by
  by_cases low : i ≤ 2
  · rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · exact nef_big_adjoint d P R B nef big
    · exact nef_big_adjoint_top d P R B nef big
  obtain ⟨D,e⟩ := mk_surjective (W * B)
  rw [← e, betti_mk]
  have h : topologicalKrullDim X < i := by
    rw [d]
    exact_mod_cast Nat.lt_of_not_ge low
  have := Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt K D.obj h
  exact Module.finrank_zero_of_subsingleton

include d P R nef big in
/-- The numerical answer with no division or rounding. -/
theorem nef_big_adjoint_sections :
    2 * (betti K (W * B) 0 : ℤ) =
      2 + classIntersectionNumber K X B B + classIntersectionNumber K X B W := by
  have s := euler_sum d R B
  have e := R.symm (1 : LineBundleClass X)
  rw [inv_one, mul_one] at e
  have t := classIntersectionNumber_eq (k:=K) B⁻¹ W⁻¹
  rw [classIntersectionNumber_inv_left K d.le, classIntersectionNumber_inv_right K d.le,
      neg_neg, inv_inv, inv_inv] at t
  change classIntersectionNumber K X B W =
    euler K (1 : LineBundleClass X) - euler K B - euler K W + euler K (B * W) at t
  rw [mul_comm B W, ← e] at t
  rw [R.symm B] at s
  rw [surface_euler K (W*B), nef_big_adjoint d P R B nef big,
    nef_big_adjoint_top d P R B nef big] at s t
  omega

include d R in
/-- In the formulation using prime divisors, all positive cohomology groups
vanish on the actual invertible sheaf. -/
theorem adjoint_line_positive [IsLocallyNoetherian X] (N : LineBundleClass X)
    (t : TestClass K W N) (D : InvertibleSheaf X) (e : mk D = W * B)
    (hn : ∀ η : CodimensionOnePoint X,
      0 ≤ classIntersectionNumber K X B (LineBundleClass.primeDivisorClass η))
    (hb : 0 < classIntersectionNumber K X B B)
    (i : ℕ) (hi : 0 < i) : Subsingleton (Cohomology D.obj i) := by
  obtain ⟨H⟩ := test_polarization d N t
  apply ss_of_rank (K:=K) D i
  rw [e]
  exact nef_big_adjoint_positive d H R B (nef_of_prime d.le B hn) hb i hi

end
end EPI.Incidence.Adjoint
