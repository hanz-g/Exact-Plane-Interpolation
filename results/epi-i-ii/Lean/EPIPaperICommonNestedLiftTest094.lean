import EPIPaperICommonNestedJointScale094

/-! I 2.6. From independent extensions to linear section tests with the precise lift kernels. -/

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
/-! Paper I, Proposition 2.6. From simultaneous canonical rows to linear section tests and their kernels. -/
open EPI.ActualNormalConnecting.Realized
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  [Smooth (X ↘ Spec (.of K))] [IsIntegral X]
  {V : Type*} [AddCommGroup V] [Module K V] {J : Type*} [Fintype J]
  {r : X ⟶ Y} {M : J → X.Modules} (d : V → Direction r)
  [∀ v, IsClosedImmersion (d v).j] [∀ v, (d v).Y.Over (Spec (.of K))]
  [∀ v, (d v).j.IsOver (Spec (.of K))]
  (P : ∀ a, LiftedLine d (M a)) (C : ∀ a, Realized K (M a))
  (t : ∀ v, Parameter (d v).j) (ht : ∀ v, Induced (d v).j (d v).ε (t v))
  (b₀ : ∀ a, Module.finrank K (Cohomology (unitLine (C a).ideal.subscheme) 0) = 1)
  [IsClosedImmersion r] {G : Type*} {z : G → Γ(Y,⊤)} (f : G → V →ₗ[K] K)
  (gen : r.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range z)))
  (ev : ∀ v, (d v).Evaluates z f v)

include ht b₀ gen ev

/-- A simultaneous normal-direction test can be transported to
linear section obstructions. In particular it suffices to compare
their kernels with the differentials of the test columns. -/
theorem linear_lifting_test
    (h : ∀ T : ∀ a, (C a).rows, ∃ v, ∀ a,
      ∃! e, (curve K (d v).j (t v) (C a).ideal).Fixed (T a) e) :
    ∃ L : V →ₗ[K] ((a : J) → (C a).group), Function.Surjective L ∧
      ∀ v a, L v a = 0 ↔ extendsIn d (P a) (C a) v := by
  obtain ⟨_,L,_,_,hl,zl,_⟩ := independent_extensions d P C f gen ev
  exact ⟨L,linear_test_surjective K d P C t ht b₀ L hl h,zl⟩
end

end
end EPI.Incidence.NormalDirections.Nested
