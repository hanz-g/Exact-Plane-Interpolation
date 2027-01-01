import EPIActualNativePullbackFrameAmbientSection
noncomputable section
namespace EPI.ActualNativePulledIdealGeneratorFrameBasis
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
theorem actual_native_pulled_frame_map_same_value
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules) (m : M ⟶ N) (U : Y.Opens)
    (a : O U.toScheme ≅ M.restrict U.ι) (b : O U.toScheme ≅ N.restrict U.ι)
    (hs : m.app U (ambientCompatibleFrameSection M U a) = ambientCompatibleFrameSection N U b) :
    let V : X.Opens := f ⁻¹ᵁ U
    let F : Y.Modules ⥤ X.Modules := pullback f
    let a' : O V.toScheme ≅ (F.obj M).restrict V.ι := pullbackOpenFrame f U M a
    let b' : O V.toScheme ≅ (F.obj N).restrict V.ι := pullbackOpenFrame f U N b
    (F.map m).app V (ambientCompatibleFrameSection (F.obj M) V a') =
      ambientCompatibleFrameSection (F.obj N) V b' := by
  let V := f ⁻¹ᵁ U
  let F := pullback f
  let sa := ambientCompatibleFrameSection M U a
  let sb := ambientCompatibleFrameSection N U b
  exact (congrArg ((F.map m).app V).hom (actual_pullback_open_frame_ambient_section f U M a)).trans
    ((actual_native_pull_section_map f m U sa).trans
      ((congrArg (actualNativePullSection f N U) hs).trans
        (actual_pullback_open_frame_ambient_section f U N b).symm))
end EPI.ActualNativePulledIdealGeneratorFrameBasis
