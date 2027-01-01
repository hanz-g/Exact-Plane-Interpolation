import EPIActualNativePullbackOpenFrameIteratedValue
import EPIActualNativePulledIncludedFrameAllOpens

/-! Transport a fixed regular ideal frame through the SAME included
ideal comparison and a further arbitrary pullback, without assuming
the ideal stays regular after the final pullback. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativePullbackSections EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualNativeIteratedIncludedIdealIso {X Y Z : Scheme.{u}}
    (j : Y ⟶ X) (p : Z ⟶ Y) (I : X.IdealSheafData) (D : Y.IdealSheafData)
    (e : (pullback j).obj I.sheaf ≅ D.sheaf) :
    (pullback (p ≫ j)).obj I.sheaf ≅ (pullback p).obj D.sheaf :=
  ((pullbackComp p j).app I.sheaf).symm ≪≫ (pullback p).mapIso e

theorem actual_native_iterated_included_ideal_frame_value {X Y Z : Scheme.{u}}
    (j : Y ⟶ X) (p : Z ⟶ Y) (I : X.IdealSheafData) (D : Y.IdealSheafData)
    (e : (pullback j).obj I.sheaf ≅ D.sheaf)
    (he : e.hom ≫ D.sheafι = nativePulledIncludedIdeal j I)
    (U : X.Opens) (a : O U.toScheme ≅ I.sheaf.restrict U.ι)
    (b : O (j ⁻¹ᵁ U).toScheme ≅ D.sheaf.restrict (j ⁻¹ᵁ U).ι)
    (hb : D.sheafι.app (j ⁻¹ᵁ U) (ambientCompatibleFrameSection D.sheaf (j ⁻¹ᵁ U) b) =
      j.app U (I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a))) :
    let V := j ⁻¹ᵁ U
    let W := (p ≫ j) ⁻¹ᵁ U
    (actualNativeIteratedIncludedIdealIso j p I D e).hom.app W
      (ambientCompatibleFrameSection ((pullback (p ≫ j)).obj I.sheaf) W
        (pullbackOpenFrame (p ≫ j) U I.sheaf a)) =
      ambientCompatibleFrameSection ((pullback p).obj D.sheaf) W
        (pullbackOpenFrame p V D.sheaf b) := by
  let V := j ⁻¹ᵁ U
  let W := (p ≫ j) ⁻¹ᵁ U
  let M := (pullback j).obj I.sheaf
  let P := pullback p
  let a₀ := pullbackOpenFrame j U I.sheaf a
  let s := ambientCompatibleFrameSection M V a₀
  let t := ambientCompatibleFrameSection D.sheaf V b
  have h₀ : e.hom.app V s = t :=
    actual_native_regular_pulled_ideal_same_inclusion_frame_value j I D e he U a b hb
  let sP := ambientCompatibleFrameSection (P.obj M) W (pullbackOpenFrame p V M a₀)
  let tP := ambientCompatibleFrameSection (P.obj D.sheaf) W (pullbackOpenFrame p V D.sheaf b)
  have h₁ : (P.map e.hom).app W sP = tP :=
    (congrArg ((P.map e.hom).app W).hom
      (actual_pullback_open_frame_ambient_section p V M a₀)).trans
      ((actual_native_pull_section_map p e.hom V s).trans
        ((congrArg (actualNativePullSection p D.sheaf V) h₀).trans
          (actual_pullback_open_frame_ambient_section p V D.sheaf b).symm))
  change (P.map e.hom).app W (((pullbackComp p j).inv.app I.sheaf).app W
    (ambientCompatibleFrameSection ((pullback (p ≫ j)).obj I.sheaf) W
      (pullbackOpenFrame (p ≫ j) U I.sheaf a))) = tP
  exact (congrArg ((P.map e.hom).app W).hom
    (actual_native_pullback_open_frame_iterated_value j p I.sheaf U a)).trans h₁

end EPI.ActualNativePulledFrameUnit
