import EPIPaperICommonNefFixedComponent

/-! A positive jump of global section dimensions gives an actual nonzero section on a Cartier subscheme, without ambient H¹ vanishing. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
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
  {I : X.IdealSheafData}
open EPI.Incidence.Coble.GeometricNef

theorem restriction_of_jump (c : I.IsEffectiveCartier)
    (h : betti K (B * mk c.toInvertibleSheaf) 0 < betti K B 0) :
    let _ := overClosed K I
    0 < betti K (LineBundleClass.pullback I.subschemeι B) 0 := by
  intro overI
  let _ : I.subscheme.Over (Spec (.of K)) := overI
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  obtain ⟨L,rfl⟩ := mk_surjective B
  obtain ⟨z,a⟩ := actual_native_closed_ideal_line_shortExact I L.obj
    (EPI.ExtRow.Thickening.frames_line L)
  have b := finite_cohomology_of_isProper K L.obj 0
  let N := (InvertibleSheaf.pullback I.subschemeι).obj L
  rw [LineBundleClass.pullback_mk,betti_mk]
  by_contra! t
  have := finite_cohomology_of_isProper K N.obj 0
  have : Subsingleton (Cohomology N.obj 0) :=
    Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero t)
  have : Subsingleton (Cohomology (EPI.ActualNormalConnecting.restricted I L.obj) 0) := this
  have q : Subsingleton (Cohomology (nativePushPullLine I.subschemeι L.obj) 0) :=
    (I.subschemeι.cohomologyPushforwardBaseLinearEquiv K (EPI.ActualNormalConnecting.restricted I L.obj) 0).injective.subsingleton
  have m := @fixed_rank K _ X _ _ a b q
  rw [← LineBundleClass.mk_tensorProduct,betti_mk,betti_mk] at h
  exact h.ne m

end
end EPI.Incidence.Coble.TwoWeights.Applications
