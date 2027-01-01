import EPIActualNativePulledProductSameInsertionSmallFrameValue

/-! The actual iterated chosen frame, with further source restriction
at each step, reads through pullbackComp and a genuine equality of
scheme arrows as the direct native frame. No alternate pullback or
frame is chosen. -/
noncomputable section
namespace EPI.ActualNativeRegularProductPullback
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_restricted_pullback_composite_frame_value
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X)
    (e : g ≫ f = k) (M : X.Modules) (U : X.Opens) (V : Y.Opens) (W : Z.Opens)
    (hV : V ≤ f ⁻¹ᵁ U) (hW : W ≤ g ⁻¹ᵁ V) (hK : W ≤ k ⁻¹ᵁ U)
    (a : O U.toScheme ≅ M.restrict U.ι) :
    let P := (pullback f).obj M
    let b := restrictedPulledProductFrame f M U V hV a
    let c := restrictedPulledProductFrame g P V W hW b
    let d := restrictedPulledProductFrame k M U W hK a
    (((pullbackComp g f) ≪≫ pullbackCongr e).app M).hom.app W
      (ambientCompatibleFrameSection ((pullback g).obj P) W c) =
        ambientCompatibleFrameSection ((pullback k).obj M) W d := by
  let P := (pullback f).obj M
  let b := restrictedPulledProductFrame f M U V hV a
  let c := restrictedPulledProductFrame g P V W hW b
  let d := restrictedPulledProductFrame k M U W hK a
  let h : W ≤ (g ≫ f) ⁻¹ᵁ U := hW.trans ((Opens.map g.base).map (homOfLE hV)).le
  let s := ambientCompatibleFrameSection M U a
  let E := (pullbackComp g f).app M
  let F := (pullbackCongr e).app M
  let z := actualNativePullSectionLE (g ≫ f) M U W h s
  have hA : ambientCompatibleFrameSection ((pullback g).obj P) W c =
      E.inv.app W z :=
    (actual_native_restricted_pulled_frame_value g P V W hW b).trans
      ((congrArg (actualNativePullSectionLE g P V W hW)
        (actual_native_restricted_pulled_frame_value f M U V hV a)).trans
          (actual_native_pull_section_LE_comp f g M U V W hV hW s).symm)
  have hB : E.hom.app W (E.inv.app W z) = z :=
    congrArg (fun m : (pullback (g ≫ f)).obj M ⟶ (pullback (g ≫ f)).obj M => m.app W z) E.inv_hom_id
  have hC : F.hom.app W z = actualNativePullSectionLE k M U W hK s :=
    actual_native_pull_section_LE_congr e M U W h hK s
  change F.hom.app W (E.hom.app W (ambientCompatibleFrameSection ((pullback g).obj P) W c)) =
      ambientCompatibleFrameSection ((pullback k).obj M) W d
  exact (congrArg (F.hom.app W).hom ((congrArg (E.hom.app W).hom hA).trans hB)).trans
    (hC.trans (actual_native_restricted_pulled_frame_value k M U W hK a).symm)

theorem actual_native_restricted_pullback_composite_frame_whole_value
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X)
    (e : g ≫ f = k) (M : X.Modules) (U : X.Opens) (V : Y.Opens)
    (hV : V ≤ f ⁻¹ᵁ U) (hW : k ⁻¹ᵁ U ≤ g ⁻¹ᵁ V)
    (a : O U.toScheme ≅ M.restrict U.ι) :
    let W := k ⁻¹ᵁ U
    let P := (pullback f).obj M
    let b := restrictedPulledProductFrame f M U V hV a
    let c := restrictedPulledProductFrame g P V W hW b
    (((pullbackComp g f) ≪≫ pullbackCongr e).app M).hom.app W
      (ambientCompatibleFrameSection ((pullback g).obj P) W c) =
        ambientCompatibleFrameSection ((pullback k).obj M) W (pullbackOpenFrame k U M a) := by
  let W := k ⁻¹ᵁ U
  let Q := (pullback k).obj M
  let s := ambientCompatibleFrameSection M U a
  let i : W ⟶ W := homOfLE le_rfl
  have hi : i = 𝟙 W := Subsingleton.elim _ _
  have hs : actualNativePullSectionLE k M U W le_rfl s = actualNativePullSection k M U s := by
    change Q.presheaf.map i.op (actualNativePullSection k M U s) = _
    rw [hi,op_id]
    exact ConcreteCategory.congr_hom (Q.presheaf.map_id (op W)) _
  exact (actual_native_restricted_pullback_composite_frame_value f g k e M U V W hV hW le_rfl a).trans
    ((actual_native_restricted_pulled_frame_value k M U W le_rfl a).trans
      (hs.trans (EPI.ActualNativePulledFrameUnit.actual_pullback_open_frame_ambient_section k U M a).symm))

end EPI.ActualNativeRegularProductPullback
