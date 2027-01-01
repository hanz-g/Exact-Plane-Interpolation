import EPIActualNativeIdealPowerGeneratorFrame

/-! A specified native regular ideal frame with the given literal
included generator has the same ambient section as the generator
frame. This remains true when pulled to an arbitrary actual scheme. -/
noncomputable section
namespace EPI.ActualNativePulledIdealGeneratorFrameBasis
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualIdealRegularFrame EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_regular_generator_frame_same_pulled_section
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (U : Y.affineOpens) (z : Γ(Y,U.val)) (hz : IsRegular z) (hU : I.ideal U=Ideal.span {z})
    (a : O U.val.toScheme ≅ I.sheaf.restrict U.val.ι)
    (ha : I.sheafι.app U.val (ambientCompatibleFrameSection I.sheaf U.val a) = z) :
    ambientCompatibleFrameSection ((pullback f).obj I.sheaf) (f⁻¹ᵁ U.val)
      (pullbackOpenFrame f U.val I.sheaf a) =
      ambientCompatibleFrameSection ((pullback f).obj I.sheaf) (f⁻¹ᵁ U.val)
        (pullbackOpenFrame f U.val I.sheaf (generatorOpenIso I U z hz.left hU U.val le_rfl)) := by
  let b := generatorOpenIso I U z hz.left hU U.val le_rfl
  have hb : I.sheafι.app U.val (ambientCompatibleFrameSection I.sheaf U.val b) = z :=
    (congrArg (I.sheafι.app U.val).hom
      (actual_native_generatorOpenIso_ambient_section_eq I U z hz.left hU)).trans
        (I.sheafι_app_sectionMk _ _)
  have h := I.sheafι_app_injective U.val (ha.trans hb.symm)
  exact (actual_pullback_open_frame_ambient_section f U.val I.sheaf a).trans
    ((congrArg _ h).trans (actual_pullback_open_frame_ambient_section f U.val I.sheaf b).symm)

end EPI.ActualNativePulledIdealGeneratorFrameBasis
