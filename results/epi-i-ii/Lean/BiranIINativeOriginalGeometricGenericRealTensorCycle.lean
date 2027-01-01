import BiranIINativeOriginalGeometricGenericSpecializationCycle
import BiranIINativeRealCycleConservation

/-! Original II Prop2.1 actual original geometric generic curve
specialization and its whole real Picard tensor class. Choose exactly
the existing strict native effective central cycle before every real
class, retain all actual component factors, extend the exact integral
degree equality to arbitrary real D, and prove the positive-cycle
detector transfer. No replacement of the given geometric curve or
independent very-general transfer. -/
namespace BiranII.NativeOriginalGeometricGenericRealTensorCycle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w


open BiranII.NativeOriginalGeometricGenericSpecializationCycle
open BiranII.NativeRealPicardCurveReadback BiranII.NativeRealCycleConservation

theorem actual_native_original_geometric_generic_real_tensor_cycle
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
    (hUnion : (⨅ i, I i) = ⊥) :
    let k := (maximalIdeal R).ResidueField
    let aR := Spec.map (CommRingCat.ofHom (algebraMap R k))
    let aF := Spec.map (CommRingCat.ofHom (algebraMap R F))
    let aFK := Spec.map (CommRingCat.ofHom (algebraMap F K))
    let jK := pullback.fst (pullback.snd r aF) aFK ≫ pullback.fst r aF
    let pK := pullback.snd (pullback.snd r aF) aFK
    let X₀ := pullback r aR
    let jR₀ := pullback.fst r aR
    let pR₀ := pullback.snd r aR
    let pJ := J.subschemeι ≫ pK
    ∃ (hPJ : IsProper pJ) (hDJ : RelativeDimensionLE 1 pJ) (s : ℕ) (V : Fin s → Scheme.{u})
      (pV : ∀ a, V a ⟶ Spec (CommRingCat.of k))
      (fV : ∀ a, V a ⟶ X₀) (n : Fin s → ℕ),
      ∃ hFacts : (∀ a, IsIntegral (V a) ∧ IsProper (pV a) ∧ topologicalKrullDim (V a) = 1 ∧
        IsClosedImmersion (fV a) ∧ fV a ≫ pR₀ = pV a ∧ 0 < n a ∧
        (∃ i, ∃ j : V a ⟶ (I i).subscheme, IsClosedImmersion j ∧ j ≫ (I i).subschemeι = fV a) ∧
        (∀ i, Set.range (fV a) ⊆ ((I i).support : Set X₀) →
          ∃ j : V a ⟶ (I i).subscheme, IsClosedImmersion j ∧ j ≫ (I i).subschemeι = fV a)),
      letI : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨pJ⟩
      letI : IsProper (J.subscheme ↘ Spec (CommRingCat.of K)) := hPJ
      letI : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of K)) := hDJ
      letI : ∀ a, (V a).Over (Spec (CommRingCat.of k)) := fun a => ⟨pV a⟩
      letI : ∀ a, IsIntegral (V a) := fun a => (hFacts a).1
      letI : ∀ a, IsProper (V a ↘ Spec (CommRingCat.of k)) := fun a => (hFacts a).2.1
      letI : ∀ a, RelativeDimensionLE 1 (V a ↘ Spec (CommRingCat.of k)) :=
        fun a => (relativeDimensionLE_iff_of_field (pV a)).2 (le_of_eq (hFacts a).2.2.1)
      ∀ D : NativeRealPic X,
        nativeRealCurveDegree K (J.subschemeι ≫ jK) D =
          (∑ a : Fin s, (n a : ℝ) * nativeRealCurveDegree k (fV a ≫ jR₀) D) ∧
        ((∀ a : Fin s, 0 ≤ nativeRealCurveDegree k (fV a ≫ jR₀) D) →
          0 ≤ nativeRealCurveDegree K (J.subschemeι ≫ jK) D ∧
          (nativeRealCurveDegree K (J.subschemeι ≫ jK) D = 0 →
            (∀ a : Fin s, nativeRealCurveDegree k (fV a ≫ jR₀) D = 0) ∧
            ∀ E : NativeRealPic X,
              (∀ a : Fin s, nativeRealCurveDegree k (fV a ≫ jR₀) D = 0 →
                nativeRealCurveDegree k (fV a ≫ jR₀) E = 0) →
              nativeRealCurveDegree K (J.subschemeι ≫ jK) E = 0)) := by
  intro k aR aF aFK jK pK X₀ jR₀ pR₀ pJ
  have hPJ : IsProper pJ := by
    let _ : IsProper (pullback.snd r aF) := inferInstance
    let _ : IsProper pK :=
      inferInstanceAs (IsProper (pullback.snd (pullback.snd r aF) aFK))
    change IsProper (J.subschemeι ≫ pK)
    infer_instance
  have hDJ : RelativeDimensionLE 1 pJ :=
    (relativeDimensionLE_iff_of_field pJ).2 hDim
  obtain ⟨s,V,pV,fV,n,hFacts,hDeg⟩ :=
    actual_native_original_geometric_generic_specialization_cycle
      R F K r hProj J hDim I hUnion
  refine ⟨hPJ,hDJ,s,V,pV,fV,n,hFacts,?_⟩
  let _ : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨pJ⟩
  let _ : IsProper (J.subscheme ↘ Spec (CommRingCat.of K)) := hPJ
  let _ : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of K)) := hDJ
  let _ : ∀ a, (V a).Over (Spec (CommRingCat.of k)) := fun a => ⟨pV a⟩
  let _ : ∀ a, IsIntegral (V a) := fun a => (hFacts a).1
  let _ : ∀ a, IsProper (V a ↘ Spec (CommRingCat.of k)) := fun a => (hFacts a).2.1
  let _ : ∀ a, RelativeDimensionLE 1 (V a ↘ Spec (CommRingCat.of k)) :=
    fun a => (relativeDimensionLE_iff_of_field (pV a)).2 (le_of_eq (hFacts a).2.2.1)
  have hIntegral (B : LineBundleClass X) :
      intersectionNumber K (J.subschemeι ≫ jK) B =
        ∑ a : Fin s, (n a : ℤ) * intersectionNumber k (fV a ≫ jR₀) B := by
    obtain ⟨L,rfl⟩ := LineBundleClass.mk_surjective B
    refine (hDeg L).trans (Finset.sum_congr rfl (fun a _ => ?_))
    apply congrArg (fun b : ℤ => (n a : ℤ) * b)
    change eulerDegree k
          (LineBundleClass.pullback (fV a) (LineBundleClass.pullback jR₀ (LineBundleClass.mk L))) =
      eulerDegree k (LineBundleClass.pullback (fV a ≫ jR₀) (LineBundleClass.mk L))
    exact congrArg (eulerDegree k)
      (LineBundleClass.pullback_comp (fV a) jR₀ (LineBundleClass.mk L))
  have hReal (D : NativeRealPic X) :
      nativeRealCurveDegree K (J.subschemeι ≫ jK) D =
        (∑ a : Fin s, (n a : ℝ) * nativeRealCurveDegree k (fV a ≫ jR₀) D) ∧
      ((∀ a : Fin s, 0 ≤ nativeRealCurveDegree k (fV a ≫ jR₀) D) →
        0 ≤ nativeRealCurveDegree K (J.subschemeι ≫ jK) D ∧
        (nativeRealCurveDegree K (J.subschemeι ≫ jK) D = 0 →
          (∀ a : Fin s, nativeRealCurveDegree k (fV a ≫ jR₀) D = 0) ∧
          ∀ E : NativeRealPic X,
            (∀ a : Fin s, nativeRealCurveDegree k (fV a ≫ jR₀) D = 0 →
              nativeRealCurveDegree k (fV a ≫ jR₀) E = 0) →
            nativeRealCurveDegree K (J.subschemeι ≫ jK) E = 0)) := by
    refine ⟨actual_native_real_cycle_conservation K k (J.subschemeι ≫ jK) V
      (fun a => fV a ≫ jR₀) n hIntegral D,?_⟩
    intro hD
    exact actual_native_real_cycle_nonnegative_and_detector K k (J.subschemeι ≫ jK) V
      (fun a => fV a ≫ jR₀) n hIntegral (fun a => (hFacts a).2.2.2.2.2.1) D hD
  exact hReal

end
end BiranII.NativeOriginalGeometricGenericRealTensorCycle
