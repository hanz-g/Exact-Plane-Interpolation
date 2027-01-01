import EPIPaperICommonTraceRestriction094
import EPIPaperICommonNefPlaneStrict093

/-! I 2.6. Negative vanishing on numerically connected divisors. -/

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
/-! Paper I, Proposition 2.6. Constants on an integral component start the induction. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2) {H : LineBundleClass X} (ha : H.IsAmple)
include dim ha

/-- An inverse prime divisor has no global sections. -/
theorem inverse_sections {I : X.IdealSheafData} [IsIntegral I.subscheme]
    (c : I.IsEffectiveCartier) : betti K (mk c.toInvertibleSheaf) 0 = 0 := by
  by_contra ne
  have he := effective_of_sections K (Nat.pos_of_ne_zero ne)
  have q := classIntersectionNumber_nonneg_of_mem_effectiveClasses K dim he ha
  have r := curve_positive K dim c ha
  have neg : 0 < classIntersectionNumber K X (EPI.Incidence.Coble.GeometricNef.divisor c) H := Int.cast_pos.mp r
  rw [EPI.Incidence.Coble.GeometricNef.divisor,classIntersectionNumber_inv_left K dim.le] at neg
  change 0 ≤ classIntersectionNumber K X (mk c.toInvertibleSheaf) H at q
  omega

theorem first_component [IsAlgClosed K] {I : X.IdealSheafData} [IsIntegral I.subscheme]
    (c : I.IsEffectiveCartier) (b : betti K (1 : LineBundleClass X) 1 = 0) :
    betti K (mk c.toInvertibleSheaf) 1 = 0 := by
  let L := InvertibleSheaf.trivial X
  obtain ⟨z,h⟩ := actual_native_closed_ideal_line_shortExact I L.obj
    (EPI.ExtRow.Thickening.frames_line L)
  have el : mk L = 1 := LineBundleClass.mk_trivial
  have a : Subsingleton (Cohomology L.obj 1) := ss_of_rank (K:=K) L 1 (by rwa [el])
  let T := L.tensorProduct c.toInvertibleSheaf
  have e : mk T = mk c.toInvertibleSheaf := by
    rw [show mk T = mk L * mk c.toInvertibleSheaf from LineBundleClass.mk_tensorProduct _ _,el,one_mul]
  have t := inverse_sections (K:=K) dim ha c
  have n : Subsingleton (Cohomology (siteTensor L.obj I.sheaf) 0) :=
    ss_of_rank (K:=K) T 0 (by rwa [e])
  have m := finite_cohomology_of_isProper K L.obj 0
  have g := rank_restricted_unit (K:=K) (I:=I) el
  have := Module.finite_of_finrank_eq_succ g
  have i : Module.finrank K (Cohomology L.obj 0) = 1 := by
    rw [← betti_mk,el]
    exact constant_rank
  have q := onto_zero K h n (i.trans g.symm)
  have : Subsingleton (Cohomology T.obj 1) := first_lift h a q
  rw [← e,betti_mk]
  exact Module.finrank_zero_of_subsingleton
end

section
/-! Paper I, Proposition 2.6. Vanishing for negative one-connected divisors on regular surfaces. -/
variable [IsAlgClosed K] [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2) {H : LineBundleClass X} (ha : H.IsAmple)
include dim ha

/-- Numerical one-connectedness implies negative H¹ vanishing on a
surface with H¹(𝒪)=0. No assumption on the characteristic is used. -/
theorem connected_vanish (b : betti K (1 : LineBundleClass X) 1 = 0)
    {D : Additive (LineBundleClass X)} (hD : D ∈ X.effectiveClasses)
    (conn : ∀ a c : Additive (LineBundleClass X), a ∈ X.effectiveClasses →
      c ∈ X.effectiveClasses → a ≠ 0 → c ≠ 0 → a+c = D → 0 < meet K a c) :
    betti K D.toMul⁻¹ 1 = 0 := by
  refine connected_induction dim hD conn ha (fun a => betti K a.toMul⁻¹ 1 = 0) ?_ ?_
  · simpa using b
  intro a p I i c r
  change betti K (a.toMul *
    (mk c.toInvertibleSheaf)⁻¹)⁻¹ 1 = 0
  rw [mul_inv,inv_inv]
  rcases r with rfl|r
  · simpa using first_component dim ha c b
  · apply negative_subtract dim.le c p
    rw [classIntersectionNumber_inv_right K dim.le,classIntersectionNumber_comm]
    exact neg_neg_of_pos r

/-- This also handles nef and big classes once they are effective. -/
theorem effective_vanish {ι : Type*} [Fintype ι] (P : PlaneData K ι X)
    (b : betti K (1 : LineBundleClass X) 1 = 0)
    (D : LineBundleClass X) (hD : Additive.ofMul D ∈ X.effectiveClasses)
    (nef : ∀ A : Additive (LineBundleClass X), A ∈ X.effectiveClasses →
      0 ≤ classIntersectionNumber K X A.toMul D)
    (big : 0 < classIntersectionNumber K X D D) :
    betti K D⁻¹ 1 = 0 := by
  apply connected_vanish dim ha b hD
  intro a c ef eg u v w
  have h : a.toMul * c.toMul = D := congrArg Additive.toMul w
  apply positive_split P dim.le (A:=a.toMul) (B:=c.toMul) u v
  · rw [h]
    exact nef _ ef
  · rw [h]
    exact nef _ eg
  · rwa [h]
end

end
end EPI.Incidence.SurfaceTrace
