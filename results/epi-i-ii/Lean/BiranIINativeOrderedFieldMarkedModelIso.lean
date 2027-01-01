import BiranIINativeOrderedConfigurationBaseChange
import BiranIINativeFlatMarkedBlowupTransport

/-! Actual field-isomorphic ordered test marks on the same native
original X/S. The given exact parameter-map equality is discharged
by generic field-point conjugacy. Here the already verified
ordered base-change and marked flat Cartier readback give the
canonical actual scheme isomorphisms, not new arbitrary model
identification. Every individual labelled section, ideal and line
class and both authentic projections are kept. -/
namespace BiranII.NativeOrderedFieldMarkedModelIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeUniversalOrderedBlowup
open TauCeti.AlgebraicGeometry.LineBundleClass
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ordered_field_marked_model_iso
    {X S : Scheme.{u}} {K L : Type u} [Field K] [Field L] (e : K ≃+* L)
    (p : X ⟶ S) [IsSeparated p] (n : ℕ)
    (t : Spec (.of K) ⟶ orderedPower p n)
    (t' : Spec (.of L) ⟶ orderedPower p n)
    (ht : ∀ x : Spec (.of K), t x ∈ orderedDistinctOpen p n)
    (hT : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ t = t') :
    let a := Spec.map (CommRingCat.ofHom e.toRingHom)
    let Y := orderedConfigurationAmbient p n t
    let Y' := orderedConfigurationAmbient p n t'
    let π := orderedConfigurationAmbientGround p n t
    let π' := orderedConfigurationAmbientGround p n t'
    let q := orderedConfigurationAmbientOriginal p n t
    let q' := orderedConfigurationAmbientOriginal p n t'
    let m (i : Fin n) := orderedConfigurationSection p n t i
    let m' (i : Fin n) := orderedConfigurationSection p n t' i
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let I' : Y'.IdealSheafData := ⨅ i, (m' i).ker
    ∃ (A : Y' ≅ Y) (B : I'.blowup ≅ I.blowup)
        (hCart : ∀ i, ((m i).ker.comap I.blowupToBase).IsEffectiveCartier)
        (hCart' : ∀ i, ((m' i).ker.comap I'.blowupToBase).IsEffectiveCartier),
      IsPullback A.hom π' π a ∧ A.hom ≫ q = q' ∧
      (∀ i, m' i ≫ A.hom = a ≫ m i) ∧
      (∀ i, (m' i).ker = (m i).ker.comap A.hom) ∧
      I' = I.comap A.hom ∧
      IsPullback I'.blowupToBase B.hom A.hom I.blowupToBase ∧
      IsPullback B.hom (I'.blowupToBase ≫ π') (I.blowupToBase ≫ π) a ∧
      B.hom ≫ I.blowupToBase ≫ q = I'.blowupToBase ≫ q' ∧
      (∀ i, ((m i).ker.comap I.blowupToBase).comap B.hom =
        (m' i).ker.comap I'.blowupToBase) ∧
      (∀ i, TauCeti.AlgebraicGeometry.LineBundleClass.pullback B.hom
        (mk (hCart i).toInvertibleSheaf) = mk (hCart' i).toInvertibleSheaf) := by
  classical
  subst t'
  intro a Y Y' π π' q q' m m' I I'
  let _ : IsIso a := inferInstanceAs (IsIso (Spec.map e.toCommRingCatIso.hom))
  let _ : Flat a := inferInstance
  obtain ⟨α,hPB,hq,hM,hK,hI⟩ :=
    BiranII.NativeOrderedConfigurationBaseChange.actual_native_ordered_configuration_basechange
      p n t ht a
  have ht' : ∀ x : Spec (.of L), (a ≫ t) x ∈ orderedDistinctOpen p n := fun x => ht (a x)
  have hOld := actual_native_ordered_configuration_test_center p n t ht
  have hNew := actual_native_ordered_configuration_test_center p n (a ≫ t) ht'
  have hC : ∀ i, ((m i).ker.comap I.blowupToBase).IsEffectiveCartier :=
    hOld.2.2.2.2.2
  have hC' : ∀ i, ((m' i).ker.comap I'.blowupToBase).IsEffectiveCartier :=
    hNew.2.2.2.2.2
  have hEq : I' = I.comap α := hI
  have hP : IsPullback α π' π a := hPB
  have hQ : α ≫ q = q' := hq
  have hK' : ∀ i, (m' i).ker = (m i).ker.comap α := hK
  let b : I'.blowup ⟶ I.blowup := I.blowupMapOfEq hEq
  have hData :=
    BiranII.NativeFlatMarkedBlowupTransport.actual_native_flat_marked_blowup_transport
      π π' a α hP q q' hQ I I' hEq m m' hK' hC hC'
  obtain ⟨hBl,hTot,hX,hIdeal,hClass⟩ := hData
  let _ : IsIso α := hP.isIso_fst_of_isIso
  let _ : IsIso b := hTot.isIso_fst_of_isIso
  exact ⟨asIso α,asIso b,hC,hC',hP,hQ,hM,hK',hEq,hBl,hTot,hX,hIdeal,hClass⟩

end
end BiranII.NativeOrderedFieldMarkedModelIso
