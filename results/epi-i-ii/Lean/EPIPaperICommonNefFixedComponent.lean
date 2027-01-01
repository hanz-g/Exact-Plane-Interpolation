import EPIPaperICommonNefNegativeRestriction

/-! Negative intersection permits subtraction without changing the space of sections. -/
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
theorem fixed_component [IsIntegral I.subscheme] (c : I.IsEffectiveCartier)
    (h : classIntersectionNumber K X (divisor c) B < 0) :
    betti K (B * mk c.toInvertibleSheaf) 0 = betti K B 0 := by
  obtain ⟨L,rfl⟩ := mk_surjective B
  obtain ⟨z,a⟩ := actual_native_closed_ideal_line_shortExact I L.obj
    (EPI.ExtRow.Thickening.frames_line L)
  have b := finite_cohomology_of_isProper K L.obj 0
  have q := restriction_zero K (X:=X) d c L h
  have m := @fixed_rank K _ X _ _ a b q
  rw [← LineBundleClass.mk_tensorProduct,betti_mk,betti_mk]
  exact m

end
end EPI.Incidence.Coble.GeometricNef
