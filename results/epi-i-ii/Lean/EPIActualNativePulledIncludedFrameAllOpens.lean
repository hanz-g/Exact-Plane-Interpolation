import EPIActualNativePullbackFrameAmbientSection
import EPIActualNativeRegularIdealPullback

/-! Same actual structure coefficient on every open under the native
pullback unit, and same-inclusion comparison of the selected pulled
regular ideal frame with the real image ideal frame. This fixes
normalization, not merely the isomorphism class of a line. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_pullback_unit_on_all_open_sections
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (r : Γ(Y,U)) :
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U) (actualNativePullSection f (O Y) U r) = f.app U r := by
  let A := pullbackPushforwardAdjunction f
  let _ : (SheafOfModules.pushforward.{u} (F := Opens.map f.base) f.toRingCatSheafHom).IsRightAdjoint :=
    A.isRightAdjoint
  let ζ : O Y ⟶ (pushforward f).obj (O X) :=
    SheafOfModules.unitToPushforwardObjUnit (F := Opens.map f.base) f.toRingCatSheafHom
  have hA : A.homEquiv _ _ (pullbackUnitIso f).hom = ζ := by
    rw [pullbackUnitIso_hom]
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (F := Opens.map f.base) f.toRingCatSheafHom
  have hU : A.unit.app (O Y) ≫ (pushforward f).map (pullbackUnitIso f).hom = ζ :=
    (A.homEquiv_unit (O Y) (O X) (pullbackUnitIso f).hom).symm.trans hA
  exact congrArg (fun k : O Y ⟶ (pushforward f).obj (O X) => k.app U r) hU

theorem actual_native_pulled_included_ideal_value_of_frame
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (U : Y.Opens) (a : O U.toScheme ≅ I.sheaf.restrict U.ι) :
    (nativePulledIncludedIdeal f I).app (f ⁻¹ᵁ U)
      (ambientCompatibleFrameSection ((pullback f).obj I.sheaf) (f ⁻¹ᵁ U)
        (pullbackOpenFrame f U I.sheaf a)) =
      f.app U (I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a)) := by
  rw [actual_pullback_open_frame_ambient_section]
  change (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U)
    (((pullback f).map I.sheafι).app (f ⁻¹ᵁ U)
      (actualNativePullSection f I.sheaf U (ambientCompatibleFrameSection I.sheaf U a))) = _
  let m : I.sheaf ⟶ O Y := I.sheafι
  let s : Γ(I.sheaf,U) := ambientCompatibleFrameSection I.sheaf U a
  have h := actual_native_pull_section_map f (M := I.sheaf) (N := O Y) m U s
  have h' := congrArg (fun z : Γ((pullback f).obj (O Y),f ⁻¹ᵁ U) =>
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U) z) h
  exact h'.trans (actual_native_pullback_unit_on_all_open_sections f U (m.app U s))

theorem actual_native_regular_pulled_ideal_same_inclusion_frame_value
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) (D : X.IdealSheafData)
    (e : (pullback f).obj I.sheaf ≅ D.sheaf)
    (he : e.hom ≫ D.sheafι = nativePulledIncludedIdeal f I)
    (U : Y.Opens) (a : O U.toScheme ≅ I.sheaf.restrict U.ι)
    (b : O (f ⁻¹ᵁ U).toScheme ≅ D.sheaf.restrict (f ⁻¹ᵁ U).ι)
    (hb : D.sheafι.app (f ⁻¹ᵁ U) (ambientCompatibleFrameSection D.sheaf (f ⁻¹ᵁ U) b) =
      f.app U (I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a))) :
    e.hom.app (f ⁻¹ᵁ U)
      (ambientCompatibleFrameSection ((pullback f).obj I.sheaf) (f ⁻¹ᵁ U)
        (pullbackOpenFrame f U I.sheaf a)) =
      ambientCompatibleFrameSection D.sheaf (f ⁻¹ᵁ U) b := by
  let V := f ⁻¹ᵁ U
  let s := ambientCompatibleFrameSection ((pullback f).obj I.sheaf) V (pullbackOpenFrame f U I.sheaf a)
  apply D.sheafι_app_injective V
  exact (congrArg (fun m : (pullback f).obj I.sheaf ⟶ O X => m.app V s) he).trans
    ((actual_native_pulled_included_ideal_value_of_frame f I U a).trans hb.symm)

end EPI.ActualNativePulledFrameUnit
