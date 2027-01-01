import EPIPaperICommonAdjointDimension094

/-! II 10.2 and 10.4. It suffices to check a nef line or fibre and its orthogonal space. -/

namespace EPI.Incidence.Adjoint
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
open MonoidalCategory CategoryTheory.Limits
open EPI.Incidence.SurfaceTrace

section
/-! Paper II, Lemmas 10.2 and 10.4. Every big nef class has positive degree. -/
open Filter
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (P : Polarization K W)

include K in
omit [IsAlgClosed K] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
theorem ample_effective : ∃ A : Additive (LineBundleClass X), A ∈ X.effectiveClasses ∧
    A.toMul.IsAmple := by
  obtain ⟨H,h⟩ := Scheme.IsProjectiveOver.exists_isAmple K X
  obtain ⟨N,hN⟩ := H.exists_isGloballyGenerated_tensorPow h
  refine ⟨Additive.ofMul (mk H ^ (N+1)),?_,h.pow (by omega)⟩
  rw [← LineBundleClass.mk_tensorPow]
  exact effective_of_sections K (sections_of_generated K _ (hN (N+1) (by omega)))

include d P in
omit [IsAlgClosed K] in
theorem positive_degree {B : LineBundleClass X}
    (nef : ∀ a : Additive (LineBundleClass X), a ∈ X.effectiveClasses →
      0 ≤ classIntersectionNumber K X a.toMul B)
    (big : 0 < classIntersectionNumber K X B B) :
    0 < P.deg (Additive.ofMul B) := by
  obtain ⟨A,a,ha⟩ := ample_effective (K:=K) (X:=X)
  have u : 0 < meet K A A := classIntersectionNumber_pos_of_isAmple K d ha ha
  have g : A ≠ 0 := by
    intro e
    rw [e,meet_zero (K:=K) d] at u
    exact lt_irrefl _ u
  by_contra! f
  have y : 0 ≤ P.deg (-Additive.ofMul B) := by rw [map_neg]; omega
  have z : 0 < meet K (-Additive.ofMul B) (-Additive.ofMul B) := by
    change 0 < classIntersectionNumber K X B⁻¹ B⁻¹
    rw [classIntersectionNumber_inv_left K d.le,classIntersectionNumber_inv_right K d.le,
      neg_neg]
    exact big
  have m := cross_pos d.le P (P.pos A a g) y u.le z
  change 0 < classIntersectionNumber K X A.toMul B⁻¹ at m
  rw [classIntersectionNumber_inv_right K d.le] at m
  exact (not_lt_of_ge (nef A a)) (neg_pos.mp m)
end

section
/-! Paper II, Lemmas 10.2 and 10.4. It is enough to check the pullback of a line or fibre. -/
open Filter
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (N : LineBundleClass X)

/-- The input N will be the pullback of a line on the plane or
of a fibre on the ruled surface. No positivity of its square is needed. -/
structure TestClass (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsIntegral Y] (C L : LineBundleClass Y) : Prop where
  nef : ∀ a : Additive (LineBundleClass Y), a ∈ Y.effectiveClasses →
    0 ≤ classIntersectionNumber k Y a.toMul L
  square : 0 ≤ classIntersectionNumber k Y L L
  negative : classIntersectionNumber k Y C L < 0
  perp : ∀ A, classIntersectionNumber k Y A L = 0 → classIntersectionNumber k Y A A ≤ 0

include d in
theorem test_polarization (t : TestClass K W N) : Nonempty (Polarization K W) := by
  obtain ⟨A,a,ha⟩ := ample_effective (K:=K) (X:=X)
  exact polarization_of_test d.le (Additive.ofMul N) (fun x => t.perp x.toMul)
    (H:=A) (fun _ h n => classIntersectionNumber_pos_of_mem_effectiveClasses K d h n ha)
    (classIntersectionNumber_pos_of_isAmple K d ha ha) (t.nef A a) t.square t.nef t.negative
end

end
end EPI.Incidence.Adjoint
