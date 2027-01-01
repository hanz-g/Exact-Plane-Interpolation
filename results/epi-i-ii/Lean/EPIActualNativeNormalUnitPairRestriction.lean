import EPIActualNativeAmbientFrameRestrictionToChosenFrame
import EPIActualNativeFrameCommonRefinement
import EPIActualNativeSectionSubopenFrame

/-! Restrict the same global native normal pairing to a true smaller
open. No independent trivialization is chosen after restriction. -/
noncomputable section
namespace EPI.ActualNativeNormalUnitPairRestriction
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualNativeAmbientFrameRestrictionToChosenFrame EPI.ActualNativeFrameTransport
open EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_normal_unit_pair_restriction
    {X : Scheme.{u}} (D A : X.Modules) (e : O X ≅ siteTensor D A)
    {U V : X.Opens} (hV : V≤U)
    (c : O U.toScheme ≅ D.restrict U.ι) (a : O U.toScheme ≅ A.restrict U.ι)
    (h : e.hom.app U (1 : Γ(X,U)) =
      ambientCompatibleFrameSection (siteTensor D A) U (actualNativeOpenTensorPairFrame D A U c a)) :
    e.hom.app V (1 : Γ(X,V)) =
      ambientCompatibleFrameSection (siteTensor D A) V (actualNativeOpenTensorPairFrame D A V
        (restrictNativeFrame D (homOfLE hV) c) (restrictNativeFrame A (homOfLE hV) a)) := by
  let c' := restrictNativeFrame D (homOfLE hV) c
  let a' := restrictNativeFrame A (homOfLE hV) a
  let s := ambientCompatibleFrameSection (siteTensor D A) U (actualNativeOpenTensorPairFrame D A U c a)
  let s' := ambientCompatibleFrameSection (siteTensor D A) V (actualNativeOpenTensorPairFrame D A V c' a')
  have hc : D.presheaf.map (homOfLE hV).op (ambientCompatibleFrameSection D U c) =
      (1 : Γ(X,V)) • ambientCompatibleFrameSection D V c' :=
    (actual_over_site_frame_section_restrict D hV c).symm.trans (one_smul _ _).symm
  have ha : A.presheaf.map (homOfLE hV).op (ambientCompatibleFrameSection A U a) =
      (1 : Γ(X,V)) • ambientCompatibleFrameSection A V a' :=
    (actual_over_site_frame_section_restrict A hV a).symm.trans (one_smul _ _).symm
  have hR : (siteTensor D A).presheaf.map (homOfLE hV).op s = s' :=
    (actual_native_tensor_frame_ambient_restriction_to_chosen D A hV c' c a' a 1 1 hc ha).trans
      (by rw [one_mul,one_smul])
  have hNat : e.hom.app V (X.presheaf.map (homOfLE hV).op (1 : Γ(X,U))) =
      (siteTensor D A).presheaf.map (homOfLE hV).op (e.hom.app U (1 : Γ(X,U))) :=
    ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE hV).op) (1 : Γ(X,U))
  rw [map_one,h] at hNat
  exact hNat.trans hR
end EPI.ActualNativeNormalUnitPairRestriction
