import EPIActualNativePullbackFrameAmbientSection

/-! A global frame through an actual factorization into an open has
the literal adjunction section value on that open. Keep the precise
pullbackComp and pullbackCongr used in original geometry. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualNativeFactorOpenGlobalFrame
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (a : X ⟶ U.toScheme) (ha : a ≫ U.ι = f)
    (M : Y.Modules) (e : O U.toScheme ≅ M.restrict U.ι) : O X ≅ (pullback f).obj M :=
  (pullbackUnitIso a).symm ≪≫
    (pullback a).mapIso (e ≪≫ (restrictFunctorIsoPullback U.ι).app M) ≪≫
    (pullbackComp a U.ι).app M ≪≫ (pullbackCongr ha).app M

theorem actual_native_factor_open_global_frame_value
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (a : X ⟶ U.toScheme) (ha : a ≫ U.ι = f)
    (M : Y.Modules) (e : O U.toScheme ≅ M.restrict U.ι)
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U) :
    (actualNativeFactorOpenGlobalFrame f U a ha M e).hom.app ⊤ (1 : Γ(X,⊤)) =
      actualNativePullSectionLE f M U ⊤ h (ambientCompatibleFrameSection M U e) := by
  let TU := (pullback U.ι).obj M
  let q := (restrictFunctorIsoPullback U.ι).app M
  let j := (pullbackComp a U.ι).app M
  let c := (pullbackCongr ha).app M
  let e' : O U.toScheme ⟶ TU := e.hom ≫ q.hom
  let s := ambientCompatibleFrameSection M U e
  let hU : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := U.ι_preimage_self.ge
  let hA : (⊤ : X.Opens) ≤ a ⁻¹ᵁ ⊤ := le_rfl
  let hL : (⊤ : X.Opens) ≤ (a ≫ U.ι) ⁻¹ᵁ U := hA.trans (a.preimage_mono hU)
  let x : Γ((pullback a).obj TU,⊤) :=
    ((pullbackUnitIso a).inv ≫ (pullback a).map e').app ⊤ (1 : Γ(X,⊤))
  let y := actualNativePullSectionLE (a ≫ U.ι) M U ⊤ hL s
  have hChosen : e'.app ⊤ (1 : Γ(U.toScheme,⊤)) =
      actualNativePullSectionLE U.ι M U ⊤ hU s :=
    actual_open_ι_pulled_section_value_of_chosen_frame M U e hU
  have hx : x = actualNativePullSectionLE a TU ⊤ ⊤ hA (actualNativePullSectionLE U.ι M U ⊤ hU s) :=
    (actual_pulled_unit_map_value_at_one a TU e').trans
      ((congrArg (actualNativePullSection a TU ⊤) hChosen).trans
        (EPI.ActualNativePullbackSections.actualNativePullSectionLE_full a TU ⊤ (actualNativePullSectionLE U.ι M U ⊤ hU s)).symm)
  have hJ : j.inv.app ⊤ y = x :=
    (actual_native_pull_section_LE_comp U.ι a M U ⊤ ⊤ hU hA s).trans hx.symm
  have hy : j.hom.app ⊤ x = y :=
    (congrArg (j.hom.app ⊤).hom hJ.symm).trans (EPI.ActualNativePulledFrameUnit.native_inv_hom_on_section j ⊤ y)
  have hz : c.hom.app ⊤ y = actualNativePullSectionLE f M U ⊤ h s :=
    actual_native_pull_section_LE_congr ha M U ⊤ hL h s
  change c.hom.app ⊤ (j.hom.app ⊤ x) = _
  exact (congrArg (c.hom.app ⊤).hom hy).trans hz

end EPI.ActualNativePulledFrameUnit
