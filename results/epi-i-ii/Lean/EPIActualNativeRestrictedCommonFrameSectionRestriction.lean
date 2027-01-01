import EPIPaperISexticOriginalCobleCubicCommonFrameIncludedCoefficient

/-! The actual common-frame section read through the old open
scheme is a restriction of one single ambient frame section. -/
noncomputable section
namespace EPI.ActualNativeRestrictedCommonFrame
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualNativeRestrictedCommonOpenFrame
    {X : Scheme.{u}} {D : X.Modules} (U : X.Opens)
    (e : (O X).restrict U.ι ≅ D.restrict U.ι) :
    O U.toScheme ≅ D.restrict U.ι :=
  (restrictUnitIso U.ι).symm ≪≫ e

theorem actual_native_restricted_common_frame_section_is_restriction
    {X : Scheme.{u}} {D : X.Modules} (U : X.Opens)
    (e : (O X).restrict U.ι ≅ D.restrict U.ι) (W : U.toScheme.Opens) :
    actualNativeRestrictedCommonFrameSection U e W =
      D.presheaf.map (homOfLE (U.ι_image_le W)).op
        (ambientCompatibleFrameSection D U (actualNativeRestrictedCommonOpenFrame U e)) := by
  let E := actualNativeRestrictedCommonOpenFrame U e
  let s := ambientCompatibleFrameSection D U E
  have h := frameHom_app D U s W (1 : Γ(U.toScheme,W))
  rw [ambientCompatibleFrameSection_hom] at h
  change (D.restrictAppIso U.ι W).hom (E.hom.app W (1 : Γ(U.toScheme,W))) =
    D.presheaf.map (homOfLE (U.ι_image_le W)).op s
  simpa only [map_one,one_smul] using h

end EPI.ActualNativeRestrictedCommonFrame
