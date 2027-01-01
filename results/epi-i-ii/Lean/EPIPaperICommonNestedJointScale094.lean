import EPIPaperICommonNestedProportional094

/-! I 2.6. The pointwise normalization still gives a surjective linear map of section obstructions. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open EPI.Incidence.Coble.NormalPencil
open LineExtension
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Independent canonical extensions give a surjective linear map of section obstructions. -/
open EPI.ActualNormalConnecting.Realized
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  [Smooth (X ↘ Spec (.of K))] [IsIntegral X]
  {V : Type*} {J : Type*}
  {r : X ⟶ Y} {M : J → X.Modules} (d : V → Direction r)
  [∀ v, IsClosedImmersion (d v).j] [∀ v, (d v).Y.Over (Spec (.of K))]
  [∀ v, (d v).j.IsOver (Spec (.of K))]
  (P : ∀ a, LiftedLine d (M a)) (C : ∀ a, Realized K (M a))
  (t : ∀ v, Parameter (d v).j) (ht : ∀ v, Induced (d v).j (d v).ε (t v))
  (b₀ : ∀ a, Module.finrank K (Cohomology (unitLine (C a).ideal.subscheme) 0) = 1)

include ht b₀

theorem family_multiple (v : V) (a : J) :
    ∃ c : K, c ≠ 0 ∧
      (C a).cls (curve K (d v).j (t v) (C a).ideal) = c • familyClass d (P a) (C a) v :=
  velocity_multiple K (d v).j (C a) (t v) (ht v) (d v).T (d v).hp ((P a).N v)
    ((P a).onSlice v) (b₀ a)

variable [AddCommGroup V] [Module K V]

theorem linear_test_surjective [Fintype J]
    (L : V →ₗ[K] ((a : J) → (C a).group))
    (agreeL : ∀ v a, L v a = familyClass d (P a) (C a) v)
    (h : ∀ T : ∀ a, (C a).rows, ∃ v, ∀ a,
      ∃! e, (curve K (d v).j (t v) (C a).ideal).Fixed (T a) e) :
    Function.Surjective L := by
  let R (v : V) (a : J) : (C a).rows := curve K (d v).j (t v) (C a).ideal
  refine pure_vectors L _ (fun v a => ?_) ((prescribe_rows C R).mp h)
  rw [agreeL]
  exact family_multiple K d P C t ht b₀ v a
end

end
end EPI.Incidence.NormalDirections.Nested
