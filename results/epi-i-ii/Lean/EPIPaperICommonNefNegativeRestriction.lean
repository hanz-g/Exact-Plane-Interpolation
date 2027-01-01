import EPIPaperICommonNefNegativeCurve

/-! Every section vanishes on an integral curve of negative intersection, including singular curves. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

variable [X.IsProjectiveOver K] {A B : LineBundleClass X}
  {I : X.IdealSheafData} (d : topologicalKrullDim X ≤ 2)


include d in
theorem restriction_zero [IsIntegral I.subscheme] (c : I.IsEffectiveCartier) (L : InvertibleSheaf X)
    (h : classIntersectionNumber K X (divisor c) (mk L) < 0) :
    Subsingleton (Cohomology (nativePushPullLine I.subschemeι L.obj) 0) := by
  let _ := overClosed K I
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  have b := c.topologicalKrullDim_subscheme_le (d:=1) d
  rw [divisor,classIntersectionNumber_inv_mk_toInvertibleSheaf K I c b,
    LineBundleClass.intersectionNumber_def,LineBundleClass.pullback_mk,
    LineBundleClass.eulerDegree_mk] at h
  have : Subsingleton (Cohomology (EPI.ActualNormalConnecting.restricted I L.obj) 0) :=
    negative_curve K b ((InvertibleSheaf.pullback I.subschemeι).obj L) h
  exact (I.subschemeι.cohomologyPushforwardBaseLinearEquiv K
    (EPI.ActualNormalConnecting.restricted I L.obj) 0).injective.subsingleton

omit [X.IsProjectiveOver K] in
theorem fixed_rank {S : ShortComplex X.Modules} (h : S.ShortExact)
    [Module.Finite K (Cohomology S.X₂ 0)]
    (e : Subsingleton (Cohomology S.X₃ 0)) :
    Module.finrank K (Cohomology S.X₁ 0) = Module.finrank K (Cohomology S.X₂ 0) := by
  have := h.mono_f
  refine (LinearEquiv.ofBijective (cohomologyMapBaseLinear K X S.f 0) ?_).finrank_eq
  rw [coe_cohomologyMapBaseLinear]
  exact ⟨cohomologyMap_injective S.f,fun y => (exact_cohomologyMap_cohomologyMap h 0 y).mp (e.elim _ _)⟩

end
end EPI.Incidence.Coble.GeometricNef
