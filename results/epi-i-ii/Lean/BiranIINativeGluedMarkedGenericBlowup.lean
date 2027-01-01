import BiranIISecondCenterDisjointIdealBaseChange
import BiranIINativeDncPrimitivePicReadback
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! The actual generic pullback of a glued blowup is the native
ordinary blowup at the SAME base-changed sections. Preserve both
arrows, each individual centre ideal, and its Cartier class. The
input is the verified glued-to-official comparison for the original
relative second blowup, not an assumed generic model isomorphism. -/
namespace BiranII.NativeGluedMarkedGenericBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.SecondCenterDisjointIdealBaseChange BiranII.NativeDncPrimitivePicReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
theorem actual_native_glued_marked_generic_blowup
    {X S S' G F : Scheme.{u}} (p : X ⟶ S) (bG : G ⟶ X)
    (g : S' ⟶ S) [Flat g] {ι : Type w} [Finite ι]
    (h : ι → SplitEpi p) [∀ i, IsClosedImmersion (h i).section_]
    (hd : Pairwise fun a b => Disjoint ((h a).section_.ker.support : Set ↥X)
      ((h b).section_.ker.support : Set ↥X))
    (J : X.IdealSheafData) (hJ : J = ⨅ i, (h i).section_.ker)
    (e : G ≅ J.blowup) (he : e.hom ≫ J.blowupToBase = bG)
    (j : F ⟶ G) (rF : F ⟶ S')
    (hF : IsPullback j rF (bG ≫ p) g)
    (hCart : ∀ a, ((h a).section_.ker.comap bG).IsEffectiveCartier) :
    let T := pullback p g
    let f := pullback.fst p g
    let rT := pullback.snd p g
    let mη : ι → (S' ⟶ T) := fun a => ((h a).pullback g).section_
    let Iη : T.IdealSheafData := ⨅ a, (mη a).ker
    ∃ (eη : F ≅ Iη.blowup)
      (hCartη : ∀ a, ((mη a).ker.comap Iη.blowupToBase).IsEffectiveCartier),
      eη.hom ≫ Iη.blowupToBase ≫ f = j ≫ bG ∧
      eη.hom ≫ Iη.blowupToBase ≫ rT = rF ∧
      (∀ a, IsPullback (mη a) g f (h a).section_) ∧
      (∀ a, (mη a).ker = (h a).section_.ker.comap f) ∧
      Iη = J.comap f ∧
      (∀ a, ((h a).section_.ker.comap bG).comap j =
        ((mη a).ker.comap Iη.blowupToBase).comap eη.hom) ∧
      ∀ a, LineBundleClass.pullback j (mk (hCart a).toInvertibleSheaf) =
        LineBundleClass.pullback eη.hom (mk (hCartη a).toInvertibleSheaf) := by
  classical
  intro T f rT mη Iη
  have hM (a : ι) : IsPullback (mη a) g f (h a).section_ :=
    (h a).isPullback_pullback_section g
  have hK (a : ι) : (mη a).ker = (h a).section_.ker.comap f :=
    (h a).ker_pullback_section g
  have hI : Iη = J.comap f := by
    rw [hJ,disjoint_supported_ideal_iInf_comap (fun a => (h a).section_.ker) f hd]
    change (⨅ a, (mη a).ker) = ⨅ a, (h a).section_.ker.comap f
    exact iInf_congr hK
  let b := J.blowupMapOfEq hI
  have hBase := IsPullback.of_hasPullback p g
  let _ : Flat f := MorphismProperty.of_isPullback (P := @Flat) hBase.flip inferInstance
  have hBl : IsPullback Iη.blowupToBase b f J.blowupToBase :=
    J.isPullback_blowupMapOfEq_of_flat hI
  have hB : b ≫ J.blowupToBase = Iη.blowupToBase ≫ f :=
    J.blowupMapOfEq_blowupToBase hI
  have hTot : IsPullback b (Iη.blowupToBase ≫ rT) (J.blowupToBase ≫ p) g :=
    hBl.flip.paste_vert hBase
  have hIso : IsPullback e.hom (bG ≫ p) (J.blowupToBase ≫ p) (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by
      calc
        _ = (e.hom ≫ J.blowupToBase) ≫ p := (Category.assoc _ _ _).symm
        _ = bG ≫ p := congrArg (fun u : G ⟶ X => u ≫ p) he
        _ = _ := (Category.comp_id _).symm⟩
  have hTotG : IsPullback (j ≫ e.hom) rF (J.blowupToBase ≫ p) g := by
    simpa only [Category.comp_id] using hF.paste_horiz hIso
  let eη : F ≅ Iη.blowup := hTotG.isoPullback ≪≫ hTot.isoPullback.symm
  have hηB : eη.hom ≫ b = j ≫ e.hom := by
    change (hTotG.isoPullback.hom ≫ hTot.isoPullback.inv) ≫ b = _
    rw [Category.assoc,hTot.isoPullback_inv_fst,hTotG.isoPullback_hom_fst]
  have hηR : eη.hom ≫ Iη.blowupToBase ≫ rT = rF := by
    change (hTotG.isoPullback.hom ≫ hTot.isoPullback.inv) ≫ (Iη.blowupToBase ≫ rT) = _
    rw [Category.assoc,hTot.isoPullback_inv_snd,hTotG.isoPullback_hom_snd]
  have hηF : eη.hom ≫ Iη.blowupToBase ≫ f = j ≫ bG := by
    calc
      _ = eη.hom ≫ b ≫ J.blowupToBase := congrArg (fun u => eη.hom ≫ u) hB.symm
      _ = (eη.hom ≫ b) ≫ J.blowupToBase := (Category.assoc _ _ _).symm
      _ = (j ≫ e.hom) ≫ J.blowupToBase := congrArg (fun u => u ≫ J.blowupToBase) hηB
      _ = j ≫ (e.hom ≫ J.blowupToBase) := Category.assoc _ _ _
      _ = _ := congrArg (fun u => j ≫ u) he
  have hEq (a : ι) : ((h a).section_.ker.comap bG).comap j =
      ((mη a).ker.comap Iη.blowupToBase).comap eη.hom := by
    calc
      _ = (h a).section_.ker.comap (j ≫ bG) := (comap_comp _ _ _).symm
      _ = (h a).section_.ker.comap (eη.hom ≫ Iη.blowupToBase ≫ f) :=
        congrArg (fun u : F ⟶ X => (h a).section_.ker.comap u) hηF.symm
      _ = (((h a).section_.ker.comap f).comap Iη.blowupToBase).comap eη.hom := by
        rw [comap_comp,comap_comp]
      _ = _ := congrArg (fun L : T.IdealSheafData =>
        (L.comap Iη.blowupToBase).comap eη.hom) (hK a).symm
  let _ : Flat j := MorphismProperty.of_isPullback (P := @Flat) hF.flip inferInstance
  let _ : Flat eη.inv := inferInstance
  have hCartη (a : ι) : ((mη a).ker.comap Iη.blowupToBase).IsEffectiveCartier := by
    have hC : (((mη a).ker.comap Iη.blowupToBase).comap eη.hom).IsEffectiveCartier :=
      Eq.mp (congrArg (fun I : F.IdealSheafData => I.IsEffectiveCartier) (hEq a)) ((hCart a).comap j)
    have hD := hC.comap eη.inv
    rw [← comap_comp,eη.inv_hom_id,comap_id] at hD
    exact hD
  exact ⟨eη,hCartη,hηF,hηR,hM,hK,hI,hEq,fun a =>
    actual_native_cartier_pullback_class_via_iso j eη ((h a).section_.ker.comap bG)
      ((mη a).ker.comap Iη.blowupToBase) (hCart a) (hCartη a) (hEq a)⟩

end
end BiranII.NativeGluedMarkedGenericBlowup
