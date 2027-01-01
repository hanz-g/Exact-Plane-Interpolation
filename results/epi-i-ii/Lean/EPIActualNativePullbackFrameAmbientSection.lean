import EPIActualNativePulledFrameChosenUnitValue
import EPIActualNativePullSectionLEComposition
import BiranIINativeOpenImmersionUnitSectionBijection

/-! The actual section of the existing Cartesian open pullback frame,
read on the literal ambient preimage. All comparisons are the same
functors and arrows used in the definition of pullbackOpenFrame. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open BiranII.NativeOpenImmersionUnitSectionBijection
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualNativePulledFrameUnit
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem literal_open_native_LE_top_injective {X : Scheme.{u}} (U : X.Opens)
    (M : X.Modules) (hU : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) :
    Function.Injective (actualNativePullSectionLE U.ι M U ⊤ hU) := by
  let j : (⊤ : U.toScheme.Opens) ⟶ U.ι ⁻¹ᵁ U := homOfLE hU
  let T := (pullback U.ι).obj M
  have hj : j = eqToHom U.ι_preimage_self.symm := Subsingleton.elim _ _
  let _ : IsIso j := by rw [hj]; infer_instance
  have ha : Function.Injective (actualNativePullSection U.ι M U) :=
    (actual_native_openImmersion_unit_section_bijective U.ι U U.opensRange_ι.ge M).injective
  exact (ConcreteCategory.bijective_of_isIso (T.presheaf.map j.op)).injective.comp ha

theorem native_inv_hom_on_section {X : Scheme.{u}} {A B : X.Modules}
    (e : A ≅ B) (U : X.Opens) (s : Γ(B,U)) :
    e.hom.app U (e.inv.app U s) = s :=
  congrArg (fun m : B ⟶ B => m.app U s) e.inv_hom_id

set_option maxRecDepth 1600 in
theorem actual_pullback_open_frame_ambient_section {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (M : Y.Modules) (e : O U.toScheme ≅ M.restrict U.ι) :
    ambientCompatibleFrameSection ((pullback f).obj M) (f ⁻¹ᵁ U) (pullbackOpenFrame f U M e) =
      actualNativePullSection f M U (ambientCompatibleFrameSection M U e) := by
  let V := f ⁻¹ᵁ U
  let g := morphismRestrict f U
  let P : X.Modules := (pullback f).obj M
  let F : O V.toScheme ≅ P.restrict V.ι := pullbackOpenFrame f U M e
  let TU := (pullback U.ι).obj M
  let qU := (restrictFunctorIsoPullback U.ι).app M
  let qV := (restrictFunctorIsoPullback V.ι).app P
  let jU := (pullbackComp g U.ι).app M
  let jV := (pullbackComp V.ι f).app M
  let c := (pullbackCongr (morphismRestrict_ι f U)).app M
  let e' : O U.toScheme ⟶ TU := e.hom ≫ qU.hom
  let s : Γ(M,U) := ambientCompatibleFrameSection M U e
  let a : Γ(P,V) := ambientCompatibleFrameSection P V F
  let hU : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := U.ι_preimage_self.ge
  let hV : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := V.ι_preimage_self.ge
  let hg : (⊤ : V.toScheme.Opens) ≤ g ⁻¹ᵁ ⊤ := le_rfl
  let hL : (⊤ : V.toScheme.Opens) ≤ (g ≫ U.ι) ⁻¹ᵁ U := hg.trans (g.preimage_mono hU)
  let x : Γ((pullback g).obj TU,⊤) :=
    ((pullbackUnitIso g).inv ≫ (pullback g).map e').app ⊤ (1 : Γ(V.toScheme,⊤))
  let y := actualNativePullSectionLE (g ≫ U.ι) M U ⊤ hL s
  let z := actualNativePullSectionLE (V.ι ≫ f) M U ⊤ hV s
  let b := actualNativePullSection f M U s

  have hChosenU : e'.app ⊤ (1 : Γ(U.toScheme,⊤)) =
      actualNativePullSectionLE U.ι M U ⊤ hU s :=
    actual_open_ι_pulled_section_value_of_chosen_frame M U e hU
  have hChosenV : qV.hom.app ⊤ (F.hom.app ⊤ (1 : Γ(V.toScheme,⊤))) =
      actualNativePullSectionLE V.ι P V ⊤ hV a :=
    actual_open_ι_pulled_section_value_of_chosen_frame P V F hV

  have hx : x = actualNativePullSectionLE g TU ⊤ ⊤ hg (actualNativePullSectionLE U.ι M U ⊤ hU s) :=
    (actual_pulled_unit_map_value_at_one g TU e').trans
      ((congrArg (actualNativePullSection g TU ⊤) hChosenU).trans
        (EPI.ActualNativePullbackSections.actualNativePullSectionLE_full g TU ⊤ (actualNativePullSectionLE U.ι M U ⊤ hU s)).symm)
  have hJ : jU.inv.app ⊤ y = x :=
    (actual_native_pull_section_LE_comp U.ι g M U ⊤ ⊤ hU hg s).trans hx.symm
  have hy : jU.hom.app ⊤ x = y :=
    (congrArg (jU.hom.app ⊤).hom hJ.symm).trans (native_inv_hom_on_section jU ⊤ y)
  have hz : c.hom.app ⊤ y = z :=
    actual_native_pull_section_LE_congr (morphismRestrict_ι f U) M U ⊤ hL hV s
  have hEnd : jV.inv.app ⊤ z = actualNativePullSectionLE V.ι P V ⊤ hV b :=
    (actual_native_pull_section_LE_comp f V.ι M U V ⊤ le_rfl hV s).trans
      (congrArg (actualNativePullSectionLE V.ι P V ⊤ hV) (EPI.ActualNativePullbackSections.actualNativePullSectionLE_full f M U s))

  have hExpand : qV.hom.app ⊤ (F.hom.app ⊤ (1 : Γ(V.toScheme,⊤))) =
      jV.inv.app ⊤ (c.hom.app ⊤ (jU.hom.app ⊤ x)) := by
    let w := jV.inv.app ⊤ (c.hom.app ⊤ (jU.hom.app ⊤ x))
    change qV.hom.app ⊤ (qV.inv.app ⊤ w) = w
    exact native_inv_hom_on_section qV ⊤ w
  apply literal_open_native_LE_top_injective V P hV
  exact hChosenV.symm.trans
    (hExpand.trans ((congrArg (jV.inv.app ⊤).hom
      ((congrArg (c.hom.app ⊤).hom hy).trans hz)).trans hEnd))

end EPI.ActualNativePulledFrameUnit
