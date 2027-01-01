import EPIActualNativeSmallerOpenPullbackFrameAmbientSection
import EPIActualOverSiteDirectSubopenFrame

/-! Both native descriptions of the pulled frame on an arbitrary
smaller source open are exactly the same selected basis, read by
the same actual adjunction section. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativeLaurentChartReadback EPI.ActualOpenDualFrame
open EPI.ActualPullbackOpenFrame EPI.ActualSmallerOpenPullbackFrame EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_smaller_open_pullback_frame_eq_restricted_native
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U)
    (M : Y.Modules) (e : O U.toScheme ≅ M.restrict U.ι) :
    actualSmallerOpenPullbackFrame f U V h M e =
      restrictNativeFrame ((pullback f).obj M) (homOfLE h) (pullbackOpenFrame f U M e) := by
  let P := (pullback f).obj M
  let a := actualSmallerOpenPullbackFrame f U V h M e
  let b := restrictNativeFrame P (homOfLE h) (pullbackOpenFrame f U M e)
  let s := actualNativePullSectionLE f M U V h (ambientCompatibleFrameSection M U e)
  have ha : ambientCompatibleFrameSection P V a = s :=
    actual_smaller_open_pullback_frame_ambient_section f U V h M e
  have hb : ambientCompatibleFrameSection P V b = s :=
    (congrArg (ambientCompatibleFrameSection P V)
      (over_site_and_direct_native_subopen_frame_eq h P (pullbackOpenFrame f U M e))).trans
        ((native_direct_subopen_frame_ambient_section P h (pullbackOpenFrame f U M e)).trans
          (congrArg (P.presheaf.map (homOfLE h).op).hom (actual_pullback_open_frame_ambient_section f U M e)))
  apply Iso.ext
  exact (ambientCompatibleFrameSection_hom P V a).symm.trans
    ((congrArg (frameHom P V) (ha.trans hb.symm)).trans (ambientCompatibleFrameSection_hom P V b))

end EPI.ActualNativePulledFrameUnit
