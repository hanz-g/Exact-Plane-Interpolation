import EPIActualNativePullbackFrameAmbientSection
import EPIActualSmallerOpenPullbackFrame

/-! Read the same actual smaller-open pullback frame on the literal
source subopen, using the actual resLE morphism. The whole-open
coherence proof is specialized to this further inclusion and retains
every adjunction and the genuine native pullbackComp comparisons. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualSmallerOpenPullbackFrame BiranII.NativeOpenImmersionUnitSectionBijection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

set_option maxRecDepth 1600 in
theorem actual_smaller_open_pullback_frame_ambient_section {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (M : Y.Modules)
    (e : O U.toScheme ≅ M.restrict U.ι) :
    ambientCompatibleFrameSection ((pullback f).obj M) V (actualSmallerOpenPullbackFrame f U V h M e) =
      actualNativePullSectionLE f M U V h (ambientCompatibleFrameSection M U e) := by
  let g := f.resLE U V h
  let P : X.Modules := (pullback f).obj M
  let F : O V.toScheme ≅ P.restrict V.ι := actualSmallerOpenPullbackFrame f U V h M e
  let TU := (pullback U.ι).obj M
  let qU := (restrictFunctorIsoPullback U.ι).app M
  let qV := (restrictFunctorIsoPullback V.ι).app P
  let jU := (pullbackComp g U.ι).app M
  let jV := (pullbackComp V.ι f).app M
  let c := (pullbackCongr (Scheme.Hom.resLE_comp_ι f h)).app M
  let e' : O U.toScheme ⟶ TU := e.hom ≫ qU.hom
  let s : Γ(M,U) := ambientCompatibleFrameSection M U e
  let a : Γ(P,V) := ambientCompatibleFrameSection P V F
  let hU : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := U.ι_preimage_self.ge
  let hV : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := V.ι_preimage_self.ge
  let hg : (⊤ : V.toScheme.Opens) ≤ g ⁻¹ᵁ ⊤ := le_rfl
  let hL : (⊤ : V.toScheme.Opens) ≤ (g ≫ U.ι) ⁻¹ᵁ U := hg.trans (g.preimage_mono hU)
  let hR : (⊤ : V.toScheme.Opens) ≤ (V.ι ≫ f) ⁻¹ᵁ U := hV.trans (V.ι.preimage_mono h)
  let x : Γ((pullback g).obj TU,⊤) :=
    ((pullbackUnitIso g).inv ≫ (pullback g).map e.hom ≫ (pullback g).map qU.hom).app ⊤ (1 : Γ(V.toScheme,⊤))
  let y := actualNativePullSectionLE (g ≫ U.ι) M U ⊤ hL s
  let z := actualNativePullSectionLE (V.ι ≫ f) M U ⊤ hR s
  let b := actualNativePullSectionLE f M U V h s
  have hChosenU : e'.app ⊤ (1 : Γ(U.toScheme,⊤)) =
      actualNativePullSectionLE U.ι M U ⊤ hU s :=
    actual_open_ι_pulled_section_value_of_chosen_frame M U e hU
  have hChosenV : qV.hom.app ⊤ (F.hom.app ⊤ (1 : Γ(V.toScheme,⊤))) =
      actualNativePullSectionLE V.ι P V ⊤ hV a :=
    actual_open_ι_pulled_section_value_of_chosen_frame P V F hV
  have hx₀ : x = ((pullbackUnitIso g).inv ≫ (pullback g).map e').app ⊤ (1 : Γ(V.toScheme,⊤)) := by
    change _ = ((pullbackUnitIso g).inv ≫ (pullback g).map (e.hom ≫ qU.hom)).app ⊤ _
    rw [Functor.map_comp]
  have hx : x = actualNativePullSectionLE g TU ⊤ ⊤ hg (actualNativePullSectionLE U.ι M U ⊤ hU s) :=
    hx₀.trans ((actual_pulled_unit_map_value_at_one g TU e').trans
      ((congrArg (actualNativePullSection g TU ⊤) hChosenU).trans
        (EPI.ActualNativePullbackSections.actualNativePullSectionLE_full g TU ⊤ (actualNativePullSectionLE U.ι M U ⊤ hU s)).symm))
  have hJ : jU.inv.app ⊤ y = x :=
    (actual_native_pull_section_LE_comp U.ι g M U ⊤ ⊤ hU hg s).trans hx.symm
  have hy : jU.hom.app ⊤ x = y :=
    (congrArg (jU.hom.app ⊤).hom hJ.symm).trans (EPI.ActualNativePulledFrameUnit.native_inv_hom_on_section jU ⊤ y)
  have hz : c.hom.app ⊤ y = z :=
    actual_native_pull_section_LE_congr (Scheme.Hom.resLE_comp_ι f h) M U ⊤ hL hR s
  have hEnd : jV.inv.app ⊤ z = actualNativePullSectionLE V.ι P V ⊤ hV b :=
    actual_native_pull_section_LE_comp f V.ι M U V ⊤ h hV s
  have hExpand : qV.hom.app ⊤ (F.hom.app ⊤ (1 : Γ(V.toScheme,⊤))) =
      jV.inv.app ⊤ (c.hom.app ⊤ (jU.hom.app ⊤ x)) := by
    let w := jV.inv.app ⊤ (c.hom.app ⊤ (jU.hom.app ⊤ x))
    change qV.hom.app ⊤ (qV.inv.app ⊤ w) = w
    exact EPI.ActualNativePulledFrameUnit.native_inv_hom_on_section qV ⊤ w
  apply EPI.ActualNativePulledFrameUnit.literal_open_native_LE_top_injective V P hV
  exact hChosenV.symm.trans
    (hExpand.trans ((congrArg (jV.inv.app ⊤).hom
      ((congrArg (c.hom.app ⊤).hom hy).trans hz)).trans hEnd))

end EPI.ActualNativePulledFrameUnit
