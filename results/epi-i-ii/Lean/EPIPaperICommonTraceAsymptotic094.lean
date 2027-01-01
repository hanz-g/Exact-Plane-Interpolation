import EPIPaperICommonTracePositiveCone094
import EPIPaperICommonTraceEffective094
import TauCeti.AlgebraicGeometry.Cohomology.Ample

/-! I 2.6. Equality of ranks on negative powers. -/

namespace EPI.Incidence.SurfaceTrace
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact

section
/-! Paper I, Proposition 2.6. Euler symmetry on marked planes, before duality. -/
variable {ι : Type*} [Fintype ι] (P : PlaneData K ι X)

/-- The class -3H + ∑ Eᵢ, in total transforms. -/
def canonicalClass : LineBundleClass X := signedClass P (-3) (fun _ => -1)

theorem signed_inverse (d : ℤ) (m : ι → ℤ) :
    (signedClass P d m)⁻¹ = signedClass P (-d) (-m) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← signed_mul,add_neg_cancel,add_neg_cancel,signed_zero]

/-- Numerical symmetry of χ is a consequence of the plane polynomial
and does not invoke duality. -/
theorem dual_euler (L : LineBundleClass X) :
    euler K L⁻¹ = euler K (canonicalClass P * L) := by
  obtain ⟨d,m,rfl⟩ := signed_surj P L
  rw [signed_inverse,canonicalClass,← signed_mul]
  have u : ∀ t w, 2 * euler K (signedClass P t w) =
      (t+1)*(t+2) - ∑ i, w i*(w i+1) := P.euler_eq
  have q : 2 * euler K (signedClass P (-d) (-m)) =
      2 * euler K (signedClass P (-3+d) ((fun _ => -1)+m)) := by
    rw [u,u]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.neg_apply,Pi.add_apply]
      ring
  omega

theorem chi_canonical : euler K (canonicalClass P) = 1 := by
  simpa [euler_unit P] using (dual_euler P 1).symm
end

section
/-! Paper I, Proposition 2.6. Asymptotic vanishing in degrees zero and one for inverse twists. -/
variable [IsAlgClosed K] [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2) {H : LineBundleClass X} (ha : H.IsAmple)
  {ι : Type*} [Fintype ι] (P : PlaneData K ι X)
include dim ha

omit [IsAlgClosed K] in
theorem inverse_empty : betti K H⁻¹ 0 = 0 := by
  by_contra ne
  have h := effective_of_sections K (Nat.pos_of_ne_zero ne)
  have h₁ := classIntersectionNumber_nonneg_of_mem_effectiveClasses K dim h ha
  change 0 ≤ classIntersectionNumber K X H⁻¹ H at h₁
  rw [classIntersectionNumber_inv_left K dim.le] at h₁
  have h₂ := classIntersectionNumber_pos_of_isAmple K dim ha ha
  omega

include P in
theorem neg_ample_effective (b : betti K (1 : LineBundleClass X) 1 = 0)
    (eff : Additive.ofMul H ∈ X.effectiveClasses) : betti K H⁻¹ 1 = 0 := by
  apply effective_vanish dim ha P b H eff
  · exact fun _ e => classIntersectionNumber_nonneg_of_mem_effectiveClasses K dim e ha
  · exact classIntersectionNumber_pos_of_isAmple K dim ha ha

open Filter

include P in
theorem negative_serre (b : betti K (1 : LineBundleClass X) 1 = 0) :
    ∀ᶠ n : ℕ in atTop, betti K (H^n)⁻¹ 0 = 0 ∧ betti K (H^n)⁻¹ 1 = 0 := by
  obtain ⟨L,rfl⟩ := mk_surjective H
  obtain ⟨N,hN⟩ := L.exists_isGloballyGenerated_tensorPow ha
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  have a := ha.pow hp
  refine ⟨inverse_empty dim a,neg_ample_effective dim a P b ?_⟩
  rw [← LineBundleClass.mk_tensorPow]
  exact effective_of_sections K (sections_of_generated K _ (hN n hn))
end

section
/-! Paper I, Proposition 2.6. Equality of ranks for all sufficiently negative powers. -/
open Filter
variable [X.IsProjectiveOver K] {H : LineBundleClass X} (ha : H.IsAmple)
include ha

theorem positive_serre (B : LineBundleClass X) :
    ∀ᶠ n : ℕ in atTop, ∀ i > 0, betti K (B * H^n) i = 0 := by
  obtain ⟨L,rfl⟩ := mk_surjective H
  obtain ⟨M,rfl⟩ := mk_surjective B
  filter_upwards [L.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple ha
    (X ↘ Spec (.of K)) M.obj] with n hn
  intro i hi
  rw [← LineBundleClass.mk_objTensorPow,← LineBundleClass.mk_tensorProduct,betti_mk]
  let e := M.tensorProductObjIso (L.objTensorPow n)
  let u : Cohomology (M.tensorProduct (L.objTensorPow n)).obj i ≃+
      Cohomology (MonoidalCategoryStruct.tensorObj M.obj (TauCeti.tensorPow L.obj n)) i :=
    ((Scheme.Modules.cohomologyFunctor X i).mapIso e).addCommGroupIsoToAddEquiv
  have ht := hn i hi
  have : Subsingleton (Cohomology (M.tensorProduct (L.objTensorPow n)).obj i) :=
    u.injective.subsingleton
  exact Module.finrank_zero_of_subsingleton

variable [IsIntegral X] [IsAlgClosed K]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2)
  {ι : Type*} [Fintype ι] (P : PlaneData K ι X)

include dim in
/-- Compare the two sides on a cofinal family of line bundles. -/
theorem eventual_rank (b : betti K (1 : LineBundleClass X) 1 = 0) :
    ∀ᶠ n : ℕ in atTop,
      betti K (H^n)⁻¹ 2 = betti K (canonicalClass P * H^n) 0 := by
  filter_upwards [negative_serre dim ha P b, positive_serre (K := K) ha (canonicalClass P)] with n q r
  have m := dual_euler P (H^n)
  rw [surface_euler,surface_euler,q.1,q.2,r 1 (by decide),r 2 (by decide)] at m
  omega
end

end
end EPI.Incidence.SurfaceTrace
