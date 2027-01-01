import BiranIINativeOrderedFieldMarkedModelIso
import BiranIINativeGenericFieldPointConjugacy
import BiranIINativeSameGroundConjugateAlgEquiv
import EPINativeOrderedCountableConfiguration

/-! The very same two actual native ordered configurations over a countable
model, one chosen on the original quadratic generic arc and one generic target,
are pulled to their common algebraically closed geometric field. Neither their
marked point maps nor field embeddings are reselected. The same geometric
field has automatic equal cardinality; its uncountability follows from the
original uncountable field embedding. This provides the exact same native
conjugate marked models and every labelled exceptional Cartier readback,
independently of the all-real-line degree invariance gate. -/
namespace BiranII.NativeCommonClosedOrderedMarkedTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeUniversalOrderedBlowup
open EPI.NativeOrderedCountableConfiguration
open TauCeti.AlgebraicGeometry.LineBundleClass
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_common_closed_ordered_marked_transport
    (k K F Ω : Type u) [Field k] [Countable k]
    [Field K] [Uncountable K] [Field F] [Field Ω] [IsAlgClosed Ω]
    [Algebra k K] [Algebra k F] [Algebra k Ω]
    (iF : F →ₐ[k] Ω) (iK : K →ₐ[k] Ω)
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [GeometricallyIntegral p] [LocallyOfFiniteType p] [IsSeparated p] (n : ℕ)
    (qF : Spec (.of F) ⟶ orderedPower p n)
    (qK : Spec (.of K) ⟶ orderedPower p n)
    (hGF : qF ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (hGK : qK ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (hF : qF (genericPoint (Spec (.of F))) = (by
      let _ : IsIntegral (orderedPower p n) := actual_orderedPower_integral k p n
      exact genericPoint (orderedPower p n)))
    (hK : qK (genericPoint (Spec (.of K))) = (by
      let _ : IsIntegral (orderedPower p n) := actual_orderedPower_integral k p n
      exact genericPoint (orderedPower p n)))
    (hDistinctF : qF (genericPoint (Spec (.of F))) ∈ orderedDistinctOpen p n) :
    let aF := Spec.map (CommRingCat.ofHom iF.toRingHom)
    let aK := Spec.map (CommRingCat.ofHom iK.toRingHom)
    let tF := aF ≫ qF
    let tK := aK ≫ qK
    let Y := orderedConfigurationAmbient p n tF
    let Y' := orderedConfigurationAmbient p n tK
    let π := orderedConfigurationAmbientGround p n tF
    let π' := orderedConfigurationAmbientGround p n tK
    let q := orderedConfigurationAmbientOriginal p n tF
    let q' := orderedConfigurationAmbientOriginal p n tK
    let m (j : Fin n) := orderedConfigurationSection p n tF j
    let m' (j : Fin n) := orderedConfigurationSection p n tK j
    let I : Y.IdealSheafData := ⨅ j, (m j).ker
    let I' : Y'.IdealSheafData := ⨅ j, (m' j).ker
    ∃ (σ : Ω ≃ₐ[k] Ω) (A : Y' ≅ Y) (B : I'.blowup ≅ I.blowup)
      (hCart : ∀ j, ((m j).ker.comap I.blowupToBase).IsEffectiveCartier)
      (hCart' : ∀ j, ((m' j).ker.comap I'.blowupToBase).IsEffectiveCartier),
      let a := Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)
      tF ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ∧
      tK ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ∧
      a ≫ tF = tK ∧
      (∀ j, tF ≫ orderedProjection p n j = aF ≫ (qF ≫ orderedProjection p n j)) ∧
      (∀ j, tK ≫ orderedProjection p n j = aK ≫ (qK ≫ orderedProjection p n j)) ∧
      IsPullback A.hom π' π a ∧ A.hom ≫ q = q' ∧
      (∀ j, m' j ≫ A.hom = a ≫ m j) ∧
      (∀ j, (m' j).ker = (m j).ker.comap A.hom) ∧
      I' = I.comap A.hom ∧
      IsPullback I'.blowupToBase B.hom A.hom I.blowupToBase ∧
      IsPullback B.hom (I'.blowupToBase ≫ π') (I.blowupToBase ≫ π) a ∧
      B.hom ≫ I.blowupToBase ≫ q = I'.blowupToBase ≫ q' ∧
      (∀ j, ((m j).ker.comap I.blowupToBase).comap B.hom =
        (m' j).ker.comap I'.blowupToBase) ∧
      (∀ j, TauCeti.AlgebraicGeometry.LineBundleClass.pullback B.hom
        (mk (hCart j).toInvertibleSheaf) = mk (hCart' j).toInvertibleSheaf) := by
  classical
  intro aF aK tF tK Y Y' π π' q q' m m' I I'
  let _ : IsIntegral (orderedPower p n) := actual_orderedPower_integral k p n
  let _ : LocallyOfFiniteType (orderedGround p n) := actual_orderedGround_locallyOfFiniteType p n
  let _ : Uncountable Ω := iK.injective.uncountable
  have hSpecF : aF (genericPoint (Spec (.of Ω))) = genericPoint (Spec (.of F)) :=
    Subsingleton.elim (α := PrimeSpectrum F) _ _
  have hSpecK : aK (genericPoint (Spec (.of Ω))) = genericPoint (Spec (.of K)) :=
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  have hFΩ : tF (genericPoint (Spec (.of Ω))) = genericPoint (orderedPower p n) :=
    (congrArg (fun x : Spec (.of F) => qF x) hSpecF).trans hF
  have hKΩ : tK (genericPoint (Spec (.of Ω))) = genericPoint (orderedPower p n) :=
    (congrArg (fun x : Spec (.of K) => qK x) hSpecK).trans hK
  have hRingF :
      CommRingCat.ofHom (algebraMap k F) ≫ CommRingCat.ofHom iF.toRingHom =
        CommRingCat.ofHom (algebraMap k Ω) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact iF.commutes x
  have hRingK :
      CommRingCat.ofHom (algebraMap k K) ≫ CommRingCat.ofHom iK.toRingHom =
        CommRingCat.ofHom (algebraMap k Ω) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact iK.commutes x
  have hGFΩ : tF ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
    change (aF ≫ qF) ≫ orderedGround p n = _
    rw [Category.assoc,hGF]
    exact (Spec.map_comp _ _).symm.trans (congrArg (fun z => Spec.map z) hRingF)
  have hGKΩ : tK ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
    change (aK ≫ qK) ≫ orderedGround p n = _
    rw [Category.assoc,hGK]
    exact (Spec.map_comp _ _).symm.trans (congrArg (fun z => Spec.map z) hRingK)
  have ht : ∀ x : Spec (.of Ω), tF x ∈ orderedDistinctOpen p n := by
    intro x
    have h : aF x = genericPoint (Spec (.of F)) :=
      Subsingleton.elim (α := PrimeSpectrum F) _ _
    change qF (aF x) ∈ orderedDistinctOpen p n
    rw [h]
    exact hDistinctF
  obtain ⟨_,_,e,_,_,_,_,_,he⟩ :=
    BiranII.NativeGenericFieldPointConjugacy.actual_native_generic_field_point_conjugacy
      k Ω Ω rfl (orderedGround p n) tF tK hFΩ hKΩ
  obtain ⟨σ,_,hσ,_⟩ :=
    BiranII.NativeSameGroundConjugateAlgEquiv.actual_native_same_ground_conjugate_algEquiv
      k Ω (orderedGround p n) tF tK hGFΩ hGKΩ e he
  obtain ⟨A,B,hC,hC',hPB,hq,hm,hKer,hI,hBl,hTot,hX,hEx,hClass⟩ :=
    BiranII.NativeOrderedFieldMarkedModelIso.actual_native_ordered_field_marked_model_iso
      σ.toRingEquiv p n tF tK ht hσ
  refine ⟨σ,A,B,hC,hC',hGFΩ,hGKΩ,hσ,?_,?_,hPB,hq,hm,hKer,hI,hBl,hTot,hX,hEx,hClass⟩
  · intro j
    exact Category.assoc _ _ _
  · intro j
    exact Category.assoc _ _ _

end
end BiranII.NativeCommonClosedOrderedMarkedTransport
