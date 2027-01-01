import EPIActualNativeOverOpenRestrictionCoherence
import EPIActualNativeDirectSubopenFrameTransition

/-! The same restricted original frame, not just the same section:
the direct Rees comparison agrees with the over-site comparison in
native Hom restriction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualNativeLaurentChartReadback
universe u

theorem over_site_and_direct_native_subopen_frame_eq
    {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V)
    (M : X.Modules) (e : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι) :
    restrictNativeFrame M (homOfLE h) e = nativeDirectSubopenFrame h M e := by
  rw [restrict_native_frame_eq_direct_iso]
  symm
  unfold nativeDirectSubopenFrame nativeRestrictFrame
  exact Iso.trans_assoc _ _ _

end EPI.ActualNativeLaurentChartReadback
