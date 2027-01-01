import EPIActualNativeFactorOpenGlobalFrameValue

/-! Actual repeated pullback of the SAME global frame value via its
literal factorization. A smaller open uses the actual adjunction
section on the original ambient open, not chosen lifts. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualNativeIteratedGlobalPullbackFrame
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X)
    (hq : g ≫ f = q) (M : X.Modules) (e : O Y ≅ (pullback f).obj M) :
    O Z ≅ (pullback q).obj M :=
  (pullbackUnitIso g).symm ≪≫ (pullback g).mapIso e ≪≫
    (pullbackComp g f).app M ≪≫ (pullbackCongr hq).app M

theorem actual_native_iterated_global_pullback_frame_from_open_top_value
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X)
    (hq : g ≫ f = q) (M : X.Modules) (e : O Y ≅ (pullback f).obj M)
    (U : X.Opens) (s : Γ(M,U))
    (hf : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ U)
    (he : e.hom.app ⊤ (1 : Γ(Y,⊤)) = actualNativePullSectionLE f M U ⊤ hf s)
    (hQ : (⊤ : Z.Opens) ≤ q ⁻¹ᵁ U) :
    (actualNativeIteratedGlobalPullbackFrame f g q hq M e).hom.app ⊤ (1 : Γ(Z,⊤)) =
      actualNativePullSectionLE q M U ⊤ hQ s := by
  let B := (pullback f).obj M
  let F := actualNativeIteratedGlobalPullbackFrame f g q hq M e
  let J := (pullbackComp g f).app M
  let C := (pullbackCongr hq).app M
  let hG : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤ := le_rfl
  let hL : (⊤ : Z.Opens) ≤ (g ≫ f) ⁻¹ᵁ U := hG.trans (g.preimage_mono hf)
  let a := actualNativePullSectionLE (g ≫ f) M U ⊤ hL s
  let x := ((pullbackUnitIso g).inv ≫ (pullback g).map e.hom).app ⊤ (1 : Γ(Z,⊤))
  have hx : x = actualNativePullSectionLE g B ⊤ ⊤ hG (actualNativePullSectionLE f M U ⊤ hf s) :=
    (actual_pulled_unit_map_value_at_one g B e.hom).trans
      ((congrArg (actualNativePullSection g B ⊤) he).trans
        (EPI.ActualNativePullbackSections.actualNativePullSectionLE_full g B ⊤ (actualNativePullSectionLE f M U ⊤ hf s)).symm)
  have hJ : J.inv.app ⊤ a = x :=
    (actual_native_pull_section_LE_comp f g M U ⊤ ⊤ hf hG s).trans hx.symm
  have hJ' : J.hom.app ⊤ x = a :=
    (congrArg (J.hom.app ⊤).hom hJ.symm).trans
      (congrArg (fun z : (pullback (g ≫ f)).obj M ⟶ (pullback (g ≫ f)).obj M =>
        z.app ⊤ a) J.inv_hom_id)
  have hC : C.hom.app ⊤ a = actualNativePullSectionLE q M U ⊤ hQ s :=
    actual_native_pull_section_LE_congr hq M U ⊤ hL hQ s
  have hTop : F.hom.app ⊤ (1 : Γ(Z,⊤)) = actualNativePullSectionLE q M U ⊤ hQ s := by
    change C.hom.app ⊤ (J.hom.app ⊤ x) = _
    exact (congrArg (C.hom.app ⊤).hom hJ').trans hC
  exact hTop

end EPI.ActualNativePulledFrameUnit
