import BiranIINativeFlatMarkedBlowupTransport
import BiranIINativeUniversalOrderedBlowup

/-! A given actual geometric marked surface P, Cartesian over the
same countable model and with the same actual ordered mark projections,
is the actual canonical ordered-configuration ambient. The actual
physical labels are retained through the fixed ordering e; its actual
centre ideal and every Cartier exceptional class are derived without
assuming any marked isomorphism, centre equality or physical Cartier
hypothesis. Only the canonical labelled test centre and flat pullback
of the actual blowup map are used. -/
namespace BiranII.NativeGivenMarkedCartesianAmbientIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeUniversalOrderedBlowup
open TauCeti.AlgebraicGeometry.LineBundleClass
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_given_marked_cartesian_ambient_iso
    {Y₀ S T P : Scheme.{u}} (p₀ : Y₀ ⟶ S) [IsSeparated p₀] (n : ℕ)
    (t : T ⟶ orderedPower p₀ n)
    (ht : ∀ x : T, t x ∈ orderedDistinctOpen p₀ n)
    (r : P ⟶ Y₀) (s : P ⟶ T)
    (H : IsPullback r s p₀ (orderedConfigurationGround p₀ n t))
    (ι : Type v) (e : Fin n ≃ ι) (m' : ι → (T ⟶ P))
    (hM₀ : ∀ i, m' i ≫ r = t ≫ orderedProjection p₀ n (e.symm i))
    (hS₀ : ∀ i, m' i ≫ s = 𝟙 T) :
    let X := orderedConfigurationAmbient p₀ n t
    let π := orderedConfigurationAmbientGround p₀ n t
    let q := orderedConfigurationAmbientOriginal p₀ n t
    let m (j : Fin n) := orderedConfigurationSection p₀ n t j
    let I : X.IdealSheafData := ⨅ j, (m j).ker
    let J : P.IdealSheafData := ⨅ i, (m' i).ker
    ∃ (A : P ≅ X) (B : J.blowup ≅ I.blowup)
      (hCart : ∀ j, ((m j).ker.comap I.blowupToBase).IsEffectiveCartier)
      (hCart' : ∀ i, ((m' i).ker.comap J.blowupToBase).IsEffectiveCartier),
      A.hom ≫ q = r ∧ A.hom ≫ π = s ∧
      (∀ i, m' i ≫ A.hom = m (e.symm i)) ∧
      (∀ i, (m' i).ker = (m (e.symm i)).ker.comap A.hom) ∧
      J = I.comap A.hom ∧
      IsPullback J.blowupToBase B.hom A.hom I.blowupToBase ∧
      IsPullback B.hom (J.blowupToBase ≫ s) (I.blowupToBase ≫ π) (𝟙 T) ∧
      B.hom ≫ I.blowupToBase ≫ q = J.blowupToBase ≫ r ∧
      B.hom ≫ (I.blowupToBase ≫ π) = J.blowupToBase ≫ s ∧
      (∀ i, ((m (e.symm i)).ker.comap I.blowupToBase).comap B.hom =
        (m' i).ker.comap J.blowupToBase) ∧
      (∀ i, TauCeti.AlgebraicGeometry.LineBundleClass.pullback B.hom
        (mk (hCart (e.symm i)).toInvertibleSheaf) = mk (hCart' i).toInvertibleSheaf) := by
  classical
  intro X π q m I J
  let A : P ≅ X := H.isoPullback
  have hR : A.hom ≫ q = r := H.isoPullback_hom_fst
  have hS : A.hom ≫ π = s := H.isoPullback_hom_snd
  have hPB : IsPullback A.hom s π (𝟙 T) :=
    IsPullback.of_horiz_isIso ⟨hS.trans (Category.comp_id s).symm⟩
  have hOld := actual_native_ordered_configuration_test_center p₀ n t ht
  have hC : ∀ j, ((m j).ker.comap I.blowupToBase).IsEffectiveCartier := hOld.2.2.2.2.2
  have hM (i : ι) : m' i ≫ A.hom = m (e.symm i) := by
    apply pullback.hom_ext
    · change (m' i ≫ A.hom) ≫ q = m (e.symm i) ≫ q
      rw [Category.assoc,hR]
      exact (hM₀ i).trans (hOld.2.1 (e.symm i)).symm
    · change (m' i ≫ A.hom) ≫ π = m (e.symm i) ≫ π
      rw [Category.assoc,hS]
      exact (hS₀ i).trans (hOld.1 (e.symm i)).symm
  let _ : ∀ i : ι, IsClosedImmersion (m (e.symm i)) :=
    fun i => hOld.2.2.1 (e.symm i)
  have hK (i : ι) : (m' i).ker = (m (e.symm i)).ker.comap A.hom := by
    have hm : IsPullback (m' i ≫ s) (𝟙 T) (𝟙 T) (m (e.symm i) ≫ π) := by
      rw [hS₀ i,hOld.1 (e.symm i)]
      exact IsPullback.of_horiz_isIso ⟨rfl⟩
    have hm' : m' i ≫ A.hom = (𝟙 T) ≫ m (e.symm i) :=
      (hM i).trans (Category.id_comp _).symm
    exact ker_eq_comap_of_isPullback (m (e.symm i)) (IsPullback.of_right hm hm' hPB.flip)
  have hIJ : I.comap A.hom ≤ J := by
    apply le_iInf
    intro i
    rw [hK i]
    exact comap_mono (f := A.hom) (iInf_le (fun j => (m j).ker) (e.symm i))
  have hJI : J.comap A.inv ≤ I := by
    apply le_iInf
    intro j
    calc
      J.comap A.inv ≤ ((m' (e j)).ker).comap A.inv :=
        comap_mono (f := A.inv) (iInf_le (fun i => (m' i).ker) (e j))
      _ = ((m (e.symm (e j))).ker.comap A.hom).comap A.inv :=
        congrArg (fun L => L.comap A.inv) (hK (e j))
      _ = (m j).ker := by rw [e.symm_apply_apply,← comap_comp,A.inv_hom_id,comap_id]
  have hJI' : J ≤ I.comap A.hom := by
    have hh : (J.comap A.inv).comap A.hom ≤ I.comap A.hom :=
      comap_mono (f := A.hom) hJI
    rw [← comap_comp,A.hom_inv_id,comap_id] at hh
    exact hh
  have hI : J = I.comap A.hom := le_antisymm hJI' hIJ
  let z : J.blowup ⟶ I.blowup := I.blowupMapOfEq hI
  let _ : Flat A.hom := inferInstance
  have hBl : IsPullback J.blowupToBase z A.hom I.blowupToBase :=
    I.isPullback_blowupMapOfEq_of_flat hI
  let _ : IsIso z := hBl.isIso_snd_of_isIso
  let _ : Flat z := inferInstance
  have hZ : z ≫ I.blowupToBase = J.blowupToBase ≫ A.hom :=
    I.blowupMapOfEq_blowupToBase hI
  have hEx (i : ι) : ((m (e.symm i)).ker.comap I.blowupToBase).comap z =
      (m' i).ker.comap J.blowupToBase := by
    calc
      _ = (m (e.symm i)).ker.comap (z ≫ I.blowupToBase) := (comap_comp _ _ _).symm
      _ = (m (e.symm i)).ker.comap (J.blowupToBase ≫ A.hom) :=
        congrArg (fun a => (m (e.symm i)).ker.comap a) hZ
      _ = ((m (e.symm i)).ker.comap A.hom).comap J.blowupToBase := comap_comp _ _ _
      _ = _ := congrArg (fun a => a.comap J.blowupToBase) (hK i).symm
  have hC' (i : ι) : ((m' i).ker.comap J.blowupToBase).IsEffectiveCartier := by
    rw [← hEx i]
    exact (hC (e.symm i)).comap z
  obtain ⟨hBl₀,hTot,hQ,hEx₀,hClass⟩ :=
    BiranII.NativeFlatMarkedBlowupTransport.actual_native_flat_marked_blowup_transport
      π s (𝟙 T) A.hom hPB q r hR I J hI (fun i => m (e.symm i)) m' hK
      (fun i => hC (e.symm i)) hC'
  have hG : z ≫ (I.blowupToBase ≫ π) = J.blowupToBase ≫ s :=
    hTot.w.trans (Category.comp_id _)
  exact ⟨A,asIso z,hC,hC',hR,hS,hM,hK,hI,hBl₀,hTot,hQ,hG,hEx₀,hClass⟩

end
end BiranII.NativeGivenMarkedCartesianAmbientIso
