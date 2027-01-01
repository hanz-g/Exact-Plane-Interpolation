import BiranIINativeGivenMarkedCartesianAmbientIso
import BiranIINativeOrderedFieldMarkedModelIso

/-! The actual same physical geometric surface P has the two genuine
labelled rosters (original generic arc and original very-general
target). Their two actual canonical comparisons and the same given
base-fixing field conjugacy compose to a true automorphism of P and
a true isomorphism of the two literal physical marked blowups.
Every original marked kernel and exceptional line class is preserved,
with no numerical old-line invariance or assumed isomorphisms. -/
namespace BiranII.NativePhysicalMarkedPairConjugacy
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeUniversalOrderedBlowup
open TauCeti.AlgebraicGeometry.LineBundleClass
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_physical_marked_pair_conjugacy
    (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]
    (σ : Ω ≃ₐ[k] Ω) {Y₀ P : Scheme.{u}}
    (p₀ : Y₀ ⟶ Spec (.of k)) [IsSeparated p₀] (n : ℕ)
    (tF tK : Spec (.of Ω) ⟶ orderedPower p₀ n)
    (hGF : tF ≫ orderedGround p₀ n = Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    (hGK : tK ≫ orderedGround p₀ n = Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    (hDistinct : ∀ x : Spec (.of Ω), tF x ∈ orderedDistinctOpen p₀ n)
    (hσ : Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ tF = tK)
    (r : P ⟶ Y₀) (s : P ⟶ Spec (.of Ω))
    (H : IsPullback r s p₀ (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
    (ι : Type v) (e : Fin n ≃ ι)
    (mF mK : ι → (Spec (.of Ω) ⟶ P))
    (hMF : ∀ i, mF i ≫ r = tF ≫ orderedProjection p₀ n (e.symm i))
    (hMK : ∀ i, mK i ≫ r = tK ≫ orderedProjection p₀ n (e.symm i))
    (hSF : ∀ i, mF i ≫ s = 𝟙 _) (hSK : ∀ i, mK i ≫ s = 𝟙 _) :
    let a := Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)
    let JF : P.IdealSheafData := ⨅ i, (mF i).ker
    let JK : P.IdealSheafData := ⨅ i, (mK i).ker
    ∃ (τ : P ≅ P) (Bphys : JK.blowup ≅ JF.blowup)
      (hCartF : ∀ i, ((mF i).ker.comap JF.blowupToBase).IsEffectiveCartier)
      (hCartK : ∀ i, ((mK i).ker.comap JK.blowupToBase).IsEffectiveCartier),
      τ.hom ≫ r = r ∧ τ.hom ≫ s = s ≫ a ∧
      (∀ i, mK i ≫ τ.hom = a ≫ mF i) ∧
      (∀ i, (mK i).ker = (mF i).ker.comap τ.hom) ∧
      JK = JF.comap τ.hom ∧
      IsPullback JK.blowupToBase Bphys.hom τ.hom JF.blowupToBase ∧
      Bphys.hom ≫ JF.blowupToBase = JK.blowupToBase ≫ τ.hom ∧
      Bphys.hom ≫ (JF.blowupToBase ≫ s) = (JK.blowupToBase ≫ s) ≫ a ∧
      IsPullback Bphys.hom (JK.blowupToBase ≫ s) (JF.blowupToBase ≫ s) a ∧
      (∀ i, TauCeti.AlgebraicGeometry.LineBundleClass.pullback Bphys.hom
        (mk (hCartF i).toInvertibleSheaf) = mk (hCartK i).toInvertibleSheaf) := by
  classical
  intro a JF JK
  let XF := orderedConfigurationAmbient p₀ n tF
  let XK := orderedConfigurationAmbient p₀ n tK
  let πF := orderedConfigurationAmbientGround p₀ n tF
  let πK := orderedConfigurationAmbientGround p₀ n tK
  let qF := orderedConfigurationAmbientOriginal p₀ n tF
  let qK := orderedConfigurationAmbientOriginal p₀ n tK
  let uF (j : Fin n) := orderedConfigurationSection p₀ n tF j
  let uK (j : Fin n) := orderedConfigurationSection p₀ n tK j
  let IF : XF.IdealSheafData := ⨅ j, (uF j).ker
  let IK : XK.IdealSheafData := ⨅ j, (uK j).ker
  have HF : IsPullback r s p₀ (orderedConfigurationGround p₀ n tF) := by
    change IsPullback r s p₀ (tF ≫ orderedGround p₀ n)
    rw [hGF]
    exact H
  have HK : IsPullback r s p₀ (orderedConfigurationGround p₀ n tK) := by
    change IsPullback r s p₀ (tK ≫ orderedGround p₀ n)
    rw [hGK]
    exact H
  have htK : ∀ x : Spec (.of Ω), tK x ∈ orderedDistinctOpen p₀ n := by
    intro x
    rw [← hσ]
    exact hDistinct (a x)
  obtain ⟨AF,BF,hCF,hCartF,hRF,hGF',hMF',hKF,hIF,hBlF,_,_,_,_,hClsF⟩ :=
    BiranII.NativeGivenMarkedCartesianAmbientIso.actual_native_given_marked_cartesian_ambient_iso
      p₀ n tF hDistinct r s HF ι e mF hMF hSF
  obtain ⟨AK,BK,hCK,hCartK,hRK,hGK',hMK',hKK,hIK,hBlK,_,_,_,_,hClsK⟩ :=
    BiranII.NativeGivenMarkedCartesianAmbientIso.actual_native_given_marked_cartesian_ambient_iso
      p₀ n tK htK r s HK ι e mK hMK hSK
  obtain ⟨A,B,_,_,hA,hR,hM,hKer,hI,hBl,_,_,_,hCls⟩ :=
    BiranII.NativeOrderedFieldMarkedModelIso.actual_native_ordered_field_marked_model_iso
      σ.toRingEquiv p₀ n tF tK hDistinct hσ
  let τ : P ≅ P := AK ≪≫ A ≪≫ AF.symm
  let Bphys : JK.blowup ≅ JF.blowup := BK ≪≫ B ≪≫ BF.symm
  have hAFR : AF.inv ≫ r = qF := by
    rw [← hRF,← Category.assoc,AF.inv_hom_id,Category.id_comp]
  have hAFS : AF.inv ≫ s = πF := by
    rw [← hGF',← Category.assoc,AF.inv_hom_id,Category.id_comp]
  have hAR : A.hom ≫ qF = qK := hR
  have hAS : A.hom ≫ πF = πK ≫ a := hA.w
  have hAKR : AK.hom ≫ qK = r := hRK
  have hAKS : AK.hom ≫ πK = s := hGK'
  have hτR : τ.hom ≫ r = r := by
    calc
      _ = (AK.hom ≫ A.hom) ≫ (AF.inv ≫ r) := by
        simp only [τ,Iso.trans_hom,Iso.symm_hom,Category.assoc]
      _ = AK.hom ≫ qK := by rw [hAFR,Category.assoc,hAR]
      _ = r := hAKR
  have hτS : τ.hom ≫ s = s ≫ a := by
    calc
      _ = (AK.hom ≫ A.hom) ≫ (AF.inv ≫ s) := by
        simp only [τ,Iso.trans_hom,Iso.symm_hom,Category.assoc]
      _ = AK.hom ≫ (πK ≫ a) := by rw [hAFS,Category.assoc,hAS]
      _ = s ≫ a := by rw [← Category.assoc,hAKS]
  have hτAF : τ.hom ≫ AF.hom = AK.hom ≫ A.hom := by
    simp only [τ,Iso.trans_hom,Iso.symm_hom,Category.assoc,AF.inv_hom_id,Category.comp_id]
  have hMark (i : ι) : mK i ≫ τ.hom = a ≫ mF i := by
    have hInv : uF (e.symm i) ≫ AF.inv = mF i := by
      have hRead : mF i ≫ AF.hom = uF (e.symm i) := hMF' i
      calc
        _ = (mF i ≫ AF.hom) ≫ AF.inv :=
          congrArg (fun z : Spec (.of Ω) ⟶ XF => z ≫ AF.inv) hRead.symm
        _ = mF i := by rw [Category.assoc,AF.hom_inv_id,Category.comp_id]
    calc
      _ = ((mK i ≫ AK.hom) ≫ A.hom) ≫ AF.inv := by
        simp only [τ,Iso.trans_hom,Iso.symm_hom,Category.assoc]
      _ = (uK (e.symm i) ≫ A.hom) ≫ AF.inv :=
        congrArg (fun z => (z ≫ A.hom) ≫ AF.inv) (hMK' i)
      _ = (a ≫ uF (e.symm i)) ≫ AF.inv :=
        congrArg (fun z => z ≫ AF.inv) (hM (e.symm i))
      _ = a ≫ mF i := by rw [Category.assoc,hInv]
  have hKerPhys (i : ι) : (mK i).ker = (mF i).ker.comap τ.hom := by
    calc
      _ = (uK (e.symm i)).ker.comap AK.hom := hKK i
      _ = ((uF (e.symm i)).ker.comap A.hom).comap AK.hom :=
        congrArg (fun L => L.comap AK.hom) (hKer (e.symm i))
      _ = (uF (e.symm i)).ker.comap (AK.hom ≫ A.hom) := (comap_comp _ _ _).symm
      _ = (uF (e.symm i)).ker.comap (τ.hom ≫ AF.hom) :=
        congrArg (fun z => (uF (e.symm i)).ker.comap z) hτAF.symm
      _ = ((uF (e.symm i)).ker.comap AF.hom).comap τ.hom := comap_comp _ _ _
      _ = _ := congrArg (fun L => L.comap τ.hom) (hKF i).symm
  have hCenter : JK = JF.comap τ.hom := by
    calc
      _ = IK.comap AK.hom := hIK
      _ = (IF.comap A.hom).comap AK.hom := congrArg (fun L => L.comap AK.hom) hI
      _ = IF.comap (AK.hom ≫ A.hom) := (comap_comp _ _ _).symm
      _ = IF.comap (τ.hom ≫ AF.hom) := congrArg (fun z => IF.comap z) hτAF.symm
      _ = (IF.comap AF.hom).comap τ.hom := comap_comp _ _ _
      _ = _ := congrArg (fun L => L.comap τ.hom) hIF.symm
  have hBFInv : BF.inv ≫ JF.blowupToBase = IF.blowupToBase ≫ AF.inv := by
    apply (cancel_mono AF.hom).1
    calc
      _ = BF.inv ≫ (JF.blowupToBase ≫ AF.hom) := Category.assoc _ _ _
      _ = BF.inv ≫ (BF.hom ≫ IF.blowupToBase) := congrArg (fun z => BF.inv ≫ z) hBlF.w
      _ = IF.blowupToBase := by rw [← Category.assoc,BF.inv_hom_id,Category.id_comp]
      _ = _ := by rw [Category.assoc,AF.inv_hom_id,Category.comp_id]
  have hCompat : Bphys.hom ≫ JF.blowupToBase = JK.blowupToBase ≫ τ.hom := by
    calc
      _ = (BK.hom ≫ B.hom) ≫ (BF.inv ≫ JF.blowupToBase) := by
        simp only [Bphys,Iso.trans_hom,Iso.symm_hom,Category.assoc]
      _ = ((BK.hom ≫ B.hom) ≫ IF.blowupToBase) ≫ AF.inv := by
        rw [hBFInv,← Category.assoc]
      _ = (BK.hom ≫ (B.hom ≫ IF.blowupToBase)) ≫ AF.inv :=
        congrArg (fun z => z ≫ AF.inv) (Category.assoc _ _ _)
      _ = (BK.hom ≫ (IK.blowupToBase ≫ A.hom)) ≫ AF.inv :=
        congrArg (fun z => (BK.hom ≫ z) ≫ AF.inv) hBl.w.symm
      _ = ((BK.hom ≫ IK.blowupToBase) ≫ A.hom) ≫ AF.inv :=
        congrArg (fun z => z ≫ AF.inv) (Category.assoc _ _ _).symm
      _ = ((JK.blowupToBase ≫ AK.hom) ≫ A.hom) ≫ AF.inv :=
        congrArg (fun z => (z ≫ A.hom) ≫ AF.inv) hBlK.w.symm
      _ = _ := by simp only [τ,Iso.trans_hom,Iso.symm_hom,Category.assoc]
  have hPhysGround : Bphys.hom ≫ (JF.blowupToBase ≫ s) =
      (JK.blowupToBase ≫ s) ≫ a := by
    rw [← Category.assoc,hCompat,Category.assoc,hτS,← Category.assoc]
  have hPB : IsPullback JK.blowupToBase Bphys.hom τ.hom JF.blowupToBase :=
    (IsPullback.of_horiz_isIso ⟨hCompat⟩).flip
  let _ : IsIso a := inferInstanceAs (IsIso (Spec.map σ.toRingEquiv.toCommRingCatIso.hom))
  have hTot : IsPullback Bphys.hom (JK.blowupToBase ≫ s) (JF.blowupToBase ≫ s) a :=
    IsPullback.of_horiz_isIso ⟨hPhysGround⟩
  refine ⟨τ,Bphys,hCartF,hCartK,hτR,hτS,hMark,hKerPhys,hCenter,hPB,hCompat,hPhysGround,hTot,?_⟩
  intro i
  let EF := mk (hCF (e.symm i)).toInvertibleSheaf
  let EK := mk (hCK (e.symm i)).toInvertibleSheaf
  have hInvCls : TauCeti.AlgebraicGeometry.LineBundleClass.pullback BF.inv (mk (hCartF i).toInvertibleSheaf) = EF := by
    rw [← hClsF i,TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,BF.inv_hom_id,TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id]
  have hCCls : TauCeti.AlgebraicGeometry.LineBundleClass.pullback B.hom EF = EK := hCls (e.symm i)
  calc
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback BK.hom (TauCeti.AlgebraicGeometry.LineBundleClass.pullback B.hom
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback BF.inv (mk (hCartF i).toInvertibleSheaf))) := by
      simp only [Bphys,Iso.trans_hom,Iso.symm_hom,TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp]
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback BK.hom (TauCeti.AlgebraicGeometry.LineBundleClass.pullback B.hom EF) :=
      congrArg (fun z => TauCeti.AlgebraicGeometry.LineBundleClass.pullback BK.hom (TauCeti.AlgebraicGeometry.LineBundleClass.pullback B.hom z)) hInvCls
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback BK.hom EK := congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.pullback BK.hom) hCCls
    _ = _ := hClsK i

end
end BiranII.NativePhysicalMarkedPairConjugacy
