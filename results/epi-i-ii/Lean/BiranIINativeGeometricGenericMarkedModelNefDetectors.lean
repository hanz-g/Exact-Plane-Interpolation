import BiranIINativeOriginalGeometricGenericRealTensorCycle
import BiranIINativeRealPrimeComponentDegree

/-! Original II Proposition 2.1 actual proper formal family and its given geometric generic
integral curve. The fixed actual finite schematic prime roster and its exact original marked
models supply literal degree tests. The effective central cycle yields nonnegative generic
degree; a strictly positive model forces zero-degree curves off that component and gives the
original zero detectors. This is the native geometric specialization consumer, not the separate
very-general transfer or generic marked-blowup readback. -/
namespace BiranII.NativeGeometricGenericMarkedModelNefDetectors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open BiranII.NativeOriginalGeometricGenericRealTensorCycle BiranII.NativeRealPrimeComponentDegree
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w

/-- Literal native real intersection test on actual integral closed
curves of a marked model, with their actual field and ground maps. -/
def ActualNativeRealClosedCurveTest
    (k : Type u) [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k))
    (D : NativeRealPic Y) (test : ℝ → Prop) : Prop :=
  ∀ {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
    (f : C ⟶ Y) [IsClosedImmersion f], f ≫ q = p →
    topologicalKrullDim C = 1 →
    letI : C.Over (Spec (CommRingCat.of k)) := ⟨p⟩
    letI : IsProper (C ↘ Spec (CommRingCat.of k)) := inferInstanceAs (IsProper p)
    letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k)) :=
      inferInstanceAs (RelativeDimensionLE 1 p)
    test (nativeRealCurveDegree k f D)

theorem actual_native_geometric_generic_marked_model_nef_detectors
    (R F K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAlgClosed (ResidueField R)]
    [Field F] [Algebra R F] [IsFractionRing R F] [CharZero F]
    [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    {X : Scheme.{u}} (r : X ⟶ Spec (CommRingCat.of R)) [IsProper r]
    (hProj : let aF := Spec.map (CommRingCat.ofHom (algebraMap R F))
      let _ : (pullback r aF).Over (Spec (CommRingCat.of F)) := ⟨pullback.snd r aF⟩
      (pullback r aF).IsProjectiveOver F)
    (J : (pullback (pullback.snd r (Spec.map (CommRingCat.ofHom (algebraMap R F))))
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))).IdealSheafData)
    [hIntJ : IsIntegral J.subscheme] (hDim : topologicalKrullDim J.subscheme ≤ 1)
    {ι : Type w} [Finite ι]
    (I : ι → (pullback r
      (Spec.map (CommRingCat.ofHom (algebraMap R (maximalIdeal R).ResidueField)))).IdealSheafData)
    (hUnion : (⨅ i, I i) = ⊥)
    (k : Type u) [Field k] (e : k ≃+* (maximalIdeal R).ResidueField) :
    let kP := (maximalIdeal R).ResidueField
    let aR := Spec.map (CommRingCat.ofHom (algebraMap R kP))
    let aF := Spec.map (CommRingCat.ofHom (algebraMap R F))
    let aFK := Spec.map (CommRingCat.ofHom (algebraMap F K))
    let jK := pullback.fst (pullback.snd r aF) aFK ≫ pullback.fst r aF
    let pK := pullback.snd (pullback.snd r aF) aFK
    let _X₀ := pullback r aR
    let jR₀ := pullback.fst r aR
    let pR₀ := pullback.snd r aR
    let pJ := J.subschemeι ≫ pK
    ∀ (Model : ι → Scheme.{u}) (q : ∀ i, Model i ⟶ Spec (CommRingCat.of k))
      (v : ∀ i, (I i).subscheme ≅ Model i),
      (∀ i, (v i).hom ≫ q i = (I i).subschemeι ≫ pR₀ ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) →
      ∀ (D : NativeRealPic X) (Dmodel : ∀ i, NativeRealPic (Model i)),
        (∀ i, nativeRealPicPullback ((I i).subschemeι ≫ jR₀) D =
          nativeRealPicPullback (v i).hom (Dmodel i)) →
        (∀ i, ActualNativeRealClosedCurveTest k (q i) (Dmodel i) (fun x => 0 ≤ x)) →
        ∃ (hPJ : IsProper pJ) (hDJ : RelativeDimensionLE 1 pJ),
          letI : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨pJ⟩
          letI : IsProper (J.subscheme ↘ Spec (CommRingCat.of K)) := hPJ
          letI : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of K)) := hDJ
          0 ≤ nativeRealCurveDegree K (J.subschemeι ≫ jK) D ∧
          ∀ (i₀ : ι) (E : NativeRealPic X),
            ActualNativeRealClosedCurveTest k (q i₀) (Dmodel i₀) (fun x => 0 < x) →
            (∀ i, i ≠ i₀ → nativeRealPicPullback ((I i).subschemeι ≫ jR₀) E = 0) →
            nativeRealCurveDegree K (J.subschemeι ≫ jK) D = 0 →
            nativeRealCurveDegree K (J.subschemeι ≫ jK) E = 0 := by
  intro kP aR aF aFK jK pK X₀ jR₀ pR₀ pJ Model q v hGround D Dmodel hClass hNef
  obtain ⟨hPJ,hDJ,s,V,pV,fV,n,hFacts,hReal⟩ :=
    actual_native_original_geometric_generic_real_tensor_cycle R F K r hProj J hDim I hUnion
  refine ⟨hPJ,hDJ,?_⟩
  let _ : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨pJ⟩
  let _ : IsProper (J.subscheme ↘ Spec (CommRingCat.of K)) := hPJ
  let _ : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of K)) := hDJ
  let _ : ∀ a, (V a).Over (Spec (CommRingCat.of kP)) := fun a => ⟨pV a⟩
  let _ : ∀ a, IsIntegral (V a) := fun a => (hFacts a).1
  let _ : ∀ a, IsProper (V a ↘ Spec (CommRingCat.of kP)) := fun a => (hFacts a).2.1
  let _ : ∀ a, RelativeDimensionLE 1 (V a ↘ Spec (CommRingCat.of kP)) :=
    fun a => (relativeDimensionLE_iff_of_field (pV a)).2 (le_of_eq (hFacts a).2.2.1)
  have hFac (a : Fin s) :
      ∃ i, ∃ j : V a ⟶ (I i).subscheme,
        IsClosedImmersion j ∧ j ≫ (I i).subschemeι = fV a :=
    (hFacts a).2.2.2.2.2.2.1
  choose code j hClosed hComm using hFac
  have hPer (a : Fin s) :
      0 ≤ nativeRealCurveDegree kP (fV a ≫ jR₀) D ∧
      (ActualNativeRealClosedCurveTest k (q (code a)) (Dmodel (code a)) (fun x => 0 < x) →
        0 < nativeRealCurveDegree kP (fV a ≫ jR₀) D) ∧
      ∀ E : NativeRealPic X, nativeRealPicPullback ((I (code a)).subschemeι ≫ jR₀) E = 0 →
        nativeRealCurveDegree kP (fV a ≫ jR₀) E = 0 := by
    let P := (I (code a)).subscheme
    let p := pV a
    let qP := (I (code a)).subschemeι ≫ pR₀
    let u := Spec.map (CommRingCat.ofHom e.toRingHom)
    let jP := (I (code a)).subschemeι ≫ jR₀
    let _ : IsProper p := (hFacts a).2.1
    let _ : RelativeDimensionLE 1 p :=
      (relativeDimensionLE_iff_of_field p).2 (le_of_eq (hFacts a).2.2.1)
    let _ : IsClosedImmersion (j a) := hClosed a
    have hBase : j a ≫ qP = p := by
      calc
        _ = (j a ≫ (I (code a)).subschemeι) ≫ pR₀ := (Category.assoc _ _ _).symm
        _ = fV a ≫ pR₀ := congrArg (fun g : V a ⟶ X₀ => g ≫ pR₀) (hComm a)
        _ = _ := (hFacts a).2.2.2.2.1
    have hM : (v (code a)).hom ≫ q (code a) = qP ≫ u :=
      (hGround (code a)).trans (Category.assoc _ _ _).symm
    obtain ⟨hP₀,hD₀,hClosedModel,hGB,hDegree,hDetector⟩ :=
      actual_native_real_prime_component_degree k kP e p qP (qP ≫ u) (q (code a))
        jP jP (Iso.refl P) (v (code a)) (j a) hBase
        (Category.id_comp _) hM (Category.id_comp _)
    let p₀ := p ≫ u
    let fModel := j a ≫ (Iso.refl P).hom ≫ (v (code a)).hom
    let _ : IsProper p₀ := hP₀
    let _ : RelativeDimensionLE 1 p₀ := hD₀
    let _ : IsClosedImmersion fModel := hClosedModel
    let _ : (V a).Over (Spec (CommRingCat.of k)) := ⟨p₀⟩
    let _ : IsProper (V a ↘ Spec (CommRingCat.of k)) := hP₀
    let _ : RelativeDimensionLE 1 (V a ↘ Spec (CommRingCat.of k)) := hD₀
    have hComp : j a ≫ jP = fV a ≫ jR₀ :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun g : V a ⟶ X₀ => g ≫ jR₀) (hComm a))
    have hD : nativeRealCurveDegree kP (fV a ≫ jR₀) D =
        nativeRealCurveDegree k fModel (Dmodel (code a)) :=
      (congrArg (fun g : V a ⟶ X => nativeRealCurveDegree kP g D) hComp.symm).trans
        (hDegree D (Dmodel (code a)) (hClass (code a)))
    refine ⟨?_,?_,?_⟩
    · rw [hD]
      exact hNef (code a) p₀ fModel hGB (hFacts a).2.2.1
    · intro hStrict
      rw [hD]
      exact hStrict p₀ fModel hGB (hFacts a).2.2.1
    · intro E hE
      exact (congrArg (fun g : V a ⟶ X => nativeRealCurveDegree kP g E) hComp.symm).trans
        (hDetector E hE)
  obtain ⟨hNonnegative,hZero⟩ := (hReal D).2 (fun a => (hPer a).1)
  refine ⟨hNonnegative,?_⟩
  intro i₀ E hStrict hOff hD₀
  obtain ⟨hEach,hDetect⟩ := hZero hD₀
  apply hDetect E
  intro a _ha
  have hne : code a ≠ i₀ := by
    intro hi
    have hEqStrict :
        ActualNativeRealClosedCurveTest k (q (code a)) (Dmodel (code a)) (fun x => 0 < x) =
          ActualNativeRealClosedCurveTest k (q i₀) (Dmodel i₀) (fun x => 0 < x) :=
      congrArg (fun b : ι => ActualNativeRealClosedCurveTest k (q b) (Dmodel b) (fun x => 0 < x)) hi
    have hStrict' : ActualNativeRealClosedCurveTest k (q (code a))
        (Dmodel (code a)) (fun x => 0 < x) :=
      @Eq.mpr (ActualNativeRealClosedCurveTest k (q (code a)) (Dmodel (code a)) (fun x => 0 < x))
        (ActualNativeRealClosedCurveTest k (q i₀) (Dmodel i₀) (fun x => 0 < x)) hEqStrict hStrict
    exact (ne_of_gt ((hPer a).2.1 hStrict')) (hEach a)
  exact (hPer a).2.2 E (hOff (code a) hne)

end
end BiranII.NativeGeometricGenericMarkedModelNefDetectors
