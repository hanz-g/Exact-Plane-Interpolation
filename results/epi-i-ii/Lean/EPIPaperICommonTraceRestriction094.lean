import EPIPaperICommonTraceComponents094
import EPIPaperICommonNefNegativeRestriction
import EPIActualStructureVanishing
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-! I 2.6. Cohomology under restriction to prime components. -/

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
/-! Paper I, Proposition 2.6. The first-cohomology test for subtraction of a component. -/
theorem constant_rank [IsAlgClosed K] [IsIntegral X]
    [IsProper (X ↘ Spec (.of K))] :
    betti K (1 : LineBundleClass X) 0 = 1 := by
  rw [← LineBundleClass.mk_trivial,betti_mk]
  exact (finrank_cohomology_zero_trivial_eq_one_iff_bijective K).mpr
    (X.bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace K)

theorem ss_of_rank (L : InvertibleSheaf X) [IsProper (X ↘ Spec (.of K))] (i : ℕ)
    (h : betti K (mk L) i = 0) : Subsingleton (Cohomology L.obj i) := by
  have := finite_cohomology_of_isProper K L.obj i
  rw [betti_mk] at h
  exact (Module.finrank_eq_zero_iff_of_free K _).mp h

theorem first_lift {S : ShortComplex X.Modules} (h : S.ShortExact)
    (p : Subsingleton (Cohomology S.X₂ 1))
    (q : Function.Surjective (cohomologyMap S.g 0)) : Subsingleton (Cohomology S.X₁ 1) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y,rfl⟩ := cohomologyδ_surjective h 0 1 rfl p x
  exact (exact_cohomologyMap_cohomologyδ h 0 1 rfl y).mpr (q y)
end

section
/-! Paper I, Proposition 2.6. A rank test for surjectivity on sections. -/
variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- It suffices that the first arrow has zero source on sections
and that the two spaces in the restriction map have equal rank. -/
theorem onto_zero {S : ShortComplex X.Modules} (h : S.ShortExact)
    (no : Subsingleton (Cohomology S.X₁ 0))
    [Module.Finite k (Cohomology S.X₂ 0)]
    [Module.Finite k (Cohomology S.X₃ 0)]
    (a : Module.finrank k (Cohomology S.X₂ 0) = Module.finrank k (Cohomology S.X₃ 0)) :
    Function.Surjective (cohomologyMap S.g 0) := by
  let u := cohomologyMapBaseLinear k X S.g 0
  change Function.Surjective u
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank a).mp
  apply (injective_iff_map_eq_zero u).mpr
  intro x hx
  obtain ⟨z,e⟩ := (exact_cohomologyMap_cohomologyMap h 0 x).mp hx
  rw [no.elim z 0,map_zero] at e
  exact e.symm
end

section
/-! Paper I, Proposition 2.6. Restriction on the first component and on subsequent components. -/
variable [X.IsProjectiveOver K] {I : X.IdealSheafData} [IsIntegral I.subscheme]

theorem rank_restricted_unit [IsAlgClosed K] {L : InvertibleSheaf X}
    (e : mk L = 1) :
    Module.finrank K (Cohomology (nativePushPullLine I.subschemeι L.obj) 0) = 1 := by
  let _ := overClosed K I
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  rw [(I.subschemeι.cohomologyPushforwardBaseLinearEquiv K
    (EPI.ActualNormalConnecting.restricted I L.obj) 0).finrank_eq]
  change Module.finrank K
    (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj L).obj 0) = 1
  rw [← betti_mk,← LineBundleClass.pullback_mk,e,LineBundleClass.pullback_one]
  exact constant_rank

theorem negative_subtract (dim : topologicalKrullDim X ≤ 2)
    (c : I.IsEffectiveCartier) {A : LineBundleClass X}
    (h : betti K A 1 = 0) (neg : classIntersectionNumber K X (EPI.Incidence.Coble.GeometricNef.divisor c) A < 0) :
    betti K (A * mk c.toInvertibleSheaf) 1 = 0 := by
  obtain ⟨L,rfl⟩ := mk_surjective A
  obtain ⟨z,u⟩ := actual_native_closed_ideal_line_shortExact I L.obj
    (EPI.ExtRow.Thickening.frames_line L)
  have b := ss_of_rank (K:=K) L 1 h
  have t := restriction_zero K dim c L neg
  have : Subsingleton (Cohomology (L.tensorProduct c.toInvertibleSheaf).obj 1) :=
    subsingleton_cohomology_X₁ u 0 1 rfl t b
  rw [← LineBundleClass.mk_tensorProduct,betti_mk]
  exact Module.finrank_zero_of_subsingleton
end

end
end EPI.Incidence.SurfaceTrace
