import EPIActualClosedBoundaryCoordinateReadback
import EPIPaperISexticOriginalCobleDVRSecondWGammaHorizontalPullbackFrame
import EPIActualNativePulledProductSameInsertionSmallFrameValue

/-! Read the actual compared pulled frame on an arbitrary smaller
source open using the same comparison isomorphism. -/
noncomputable section
namespace EPI.ActualHorizontalPullbackFrame
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativePullbackSections EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_compared_pullback_frame_section_on_smaller
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (M : Y.Modules) (N : X.Modules)
    (E : N ≅ (pullback f).obj M) (e : O U.toScheme ≅ M.restrict U.ι)
    (T : X.Opens) (hT : T ≤ f ⁻¹ᵁ U) :
    ambientCompatibleFrameSection N T
      (restrictNativeFrame N (homOfLE hT) (comparedPullbackFrame f U M N E e)) =
      E.inv.app T (actualNativePullSectionLE f M U T hT (ambientCompatibleFrameSection M U e)) := by
  let P := (pullback f).obj M
  let V := f ⁻¹ᵁ U
  let F := pullbackOpenFrame f U M e
  let z := ambientCompatibleFrameSection P V F
  let j : T ⟶ V := homOfLE hT
  have hA : ambientCompatibleFrameSection N V (comparedPullbackFrame f U M N E e) = E.inv.app V z :=
    EPI.ActualClosedBoundary.nativeOpenTopLinearEquiv_natural E.inv V ((P.restrict V.ι).unitHomEquivTop F.hom)
  have hN := actual_over_site_frame_section_restrict N hT (comparedPullbackFrame f U M N E e)
  have hP := actual_over_site_frame_section_restrict P hT F
  have hNat : N.presheaf.map j.op (E.inv.app V z) = E.inv.app T (P.presheaf.map j.op z) :=
    (ConcreteCategory.congr_hom (E.inv.mapPresheaf.naturality j.op) z).symm
  exact hN.trans ((congrArg (N.presheaf.map j.op).hom hA).trans
    (hNat.trans (congrArg (E.inv.app T).hom
      (hP.symm.trans (actual_native_restricted_pulled_frame_value f M U T hT e)))))

end EPI.ActualHorizontalPullbackFrame
