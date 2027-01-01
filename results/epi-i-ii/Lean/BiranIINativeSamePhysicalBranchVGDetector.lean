import BiranIINativeOriginalPhysicalVeryGeneralNefTransport
import BiranIINativeDncPrimeBranchSpecialization
import BiranIINativeGeometricGenericMarkedModelNefDetectors

/-! Consume the exact same chosen physical central prime-component roster and
native geometric generic numeric conclusion. One very-general family is
chosen before every original real class and both sets of weights. The
actual marked source class has the flat pullback used by the checked
original same-l numerical family; the nested pullback in the native
very-general transport is its exact canonical composite. -/
namespace BiranII.NativeSamePhysicalBranchVGDetector
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open BiranII.NativeDncPrimeBranchSpecialization
open BiranII.NativeGeometricGenericMarkedModelNefDetectors
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeUniversalOrderedBlowup EPI.NativeOrderedCountableConfiguration
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'

theorem actual_native_same_physical_branch_vg_detector
    (k₀ k K : Type u) [Field k₀] [Countable k₀] [IsAlgClosed k₀]
    [Field k] [Uncountable k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
    [Algebra k₀ k] [Algebra k K] [Algebra k₀ K] [IsScalarTower k₀ k K]
    {Y₀ Y P : Scheme.{u}}
    (p₀ : Y₀ ⟶ Spec (CommRingCat.of k₀)) [IsProper p₀] [GeometricallyIntegral p₀]
    (π : Y ⟶ Spec (CommRingCat.of k)) [IsProper π] [GeometricallyIntegral π]
    (b : Y ⟶ Y₀)
    (Hb : IsPullback b π p₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))
    (r : P ⟶ Y₀) (s : P ⟶ Spec (CommRingCat.of K))
    (f : P ⟶ Y) (hr : r = f ≫ b)
    (H₀ : IsPullback r s p₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ K))))
    (H : IsPullback f s π (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (N : ℕ) (qF : Spec (CommRingCat.of K) ⟶ orderedPower p₀ N)
    (hGF : qF ≫ orderedGround p₀ N = Spec.map (CommRingCat.ofHom (algebraMap k₀ K)))
    (hF : qF (genericPoint (Spec (.of K))) = (by
      let _ : IsIntegral (orderedPower p₀ N) := actual_orderedPower_integral k₀ p₀ N
      exact genericPoint (orderedPower p₀ N)))
    (hDistinctF : qF (genericPoint (Spec (.of K))) ∈ orderedDistinctOpen p₀ N)
    {ι : Type w} {Marks : ι → Type w'} [Fintype (Σ i, Marks i)]
    (e : Fin N ≃ (Σ i, Marks i))
    (mF : (Σ i, Marks i) → (Spec (CommRingCat.of K) ⟶ P))
    (hMF : ∀ a, mF a ≫ r = qF ≫ orderedProjection p₀ N (e.symm a))
    (hSF : ∀ a, mF a ≫ s = 𝟙 _)
    {G : Scheme.{u}} {PC : Option ι → Scheme.{u}}
    {jPrime : ∀ a, PC a ⟶ G}
    {rPrime : ∀ a, PC a ⟶ Spec (CommRingCat.of k)}
    {fY : G ⟶ Y}
    {Drel : NativeRealPic Y → (ι → ℝ) → ((Σ i, Marks i) → ℝ) → NativeRealPic G}
    {HC : (Σ i, Marks i) → LineBundleClass G}
    (branch : ∀ a, NativeDncPrimeBranch k (jPrime a) (rPrime a) fY Drel HC a) :
    let JF : P.IdealSheafData := ⨅ a, (mF a).ker
    ∀ (hCartF : ∀ a, ((mF a).ker.comap JF.blowupToBase).IsEffectiveCartier),
      ∀ (_hNumeric : ∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ)
        (n : (Σ i, Marks i) → ℝ),
        let DF : NativeRealPic JF.blowup :=
          nativeRealPicPullback (JF.blowupToBase ≫ f) D₀ +
            ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (mk (hCartF a).toInvertibleSheaf)
        (∀ a, ActualNativeRealClosedCurveTest k (branch a).ground
          ((branch a).classAt D₀ nV n) (fun x => 0 ≤ x)) →
        ∀ {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of K))
          [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
          (g : C ⟶ JF.blowup) [IsClosedImmersion g],
          g ≫ JF.blowupToBase ≫ s = p → topologicalKrullDim C = 1 →
          letI : C.Over (Spec (CommRingCat.of K)) := ⟨p⟩
          letI : IsProper (C ↘ Spec (CommRingCat.of K)) := inferInstanceAs (IsProper p)
          letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of K)) :=
            inferInstanceAs (RelativeDimensionLE 1 p)
          0 ≤ nativeRealCurveDegree K g DF ∧
          (ActualNativeRealClosedCurveTest k (branch none).ground
            ((branch none).classAt D₀ nV n) (fun x => 0 < x) →
            (∀ a, 0 < n a) → 0 < nativeRealCurveDegree K g DF) ∧
          ∀ i : ι, ActualNativeRealClosedCurveTest k (branch (some i)).ground
            ((branch (some i)).classAt D₀ nV n) (fun x => 0 < x) →
            nativeRealCurveDegree K g DF = 0 →
            ∀ a : Marks i, nativeRealCurveDegree K g
              ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk (hCartF ⟨i,a⟩).toInvertibleSheaf)) = 0),
      ∃ (g : orderedPower π N ⟶ orderedPower p₀ N)
        (U : (orderedPower p₀ N).Opens),
        IsPullback g (orderedGround π N) (orderedGround p₀ N)
          (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) ∧
        Function.Surjective g ∧ IsAffineOpen U ∧
        Countable {d : Γ(orderedPower p₀ N,U) // d ≠ 0} ∧
        (∀ d : {d : Γ(orderedPower p₀ N,U) // d ≠ 0},
          Dense (↑(g ⁻¹ᵁ (orderedPower p₀ N).basicOpen d.1) : Set (orderedPower π N))) ∧
        (∀ W : (orderedPower π N).Opens, W ≠ ⊥ →
          ∃ q : Spec (.of k) ⟶ orderedPower π N,
            q ≫ orderedGround π N = 𝟙 _ ∧
            q (IsLocalRing.closedPoint k) ∈ W ∧
            ∀ d : {d : Γ(orderedPower p₀ N,U) // d ≠ 0},
              q (IsLocalRing.closedPoint k) ∈ g ⁻¹ᵁ (orderedPower p₀ N).basicOpen d.1) ∧
        (∀ q : Spec (.of k) ⟶ orderedPower π N, q ≫ orderedGround π N = 𝟙 _ →
          (∀ d : {d : Γ(orderedPower p₀ N,U) // d ≠ 0},
            q (IsLocalRing.closedPoint k) ∈ g ⁻¹ᵁ (orderedPower p₀ N).basicOpen d.1) →
          let m (a : Σ i, Marks i) := q ≫ orderedProjection π N (e.symm a)
          let I : Y.IdealSheafData := ⨅ a, (m a).ker
          Function.Injective m ∧ (∀ a, m a ≫ π = 𝟙 _) ∧
            ∃ hCart : ∀ a, ((m a).ker.comap I.blowupToBase).IsEffectiveCartier,
              ∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (n : (Σ i, Marks i) → ℝ),
                let D : NativeRealPic I.blowup :=
                  nativeRealPicPullback I.blowupToBase D₀ +
                    ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (mk (hCart a).toInvertibleSheaf)
                (∀ a, ActualNativeRealClosedCurveTest k (branch a).ground
                  ((branch a).classAt D₀ nV n) (fun x => 0 ≤ x)) →
                ∀ {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of k))
                  [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
                  (g : C ⟶ I.blowup) [IsClosedImmersion g],
                  g ≫ I.blowupToBase ≫ π = p → topologicalKrullDim C = 1 →
                  letI : C.Over (Spec (CommRingCat.of k)) := ⟨p⟩
                  letI : IsProper (C ↘ Spec (CommRingCat.of k)) := inferInstanceAs (IsProper p)
                  letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k)) :=
                    inferInstanceAs (RelativeDimensionLE 1 p)
                  0 ≤ nativeRealCurveDegree k g D ∧
                  (ActualNativeRealClosedCurveTest k (branch none).ground
                    ((branch none).classAt D₀ nV n) (fun x => 0 < x) → (∀ a, 0 < n a) → 0 < nativeRealCurveDegree k g D) ∧
                  ∀ i : ι, ActualNativeRealClosedCurveTest k (branch (some i)).ground
                    ((branch (some i)).classAt D₀ nV n) (fun x => 0 < x) → nativeRealCurveDegree k g D = 0 →
                    ∀ a : Marks i, nativeRealCurveDegree k g
                      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk (hCart ⟨i,a⟩).toInvertibleSheaf)) = 0) := by
  classical
  intro JF hCartF hNumeric
  obtain ⟨g,U,hPB,hSurj,hU,hCount,hDense,hExists,hAll⟩ :=
    BiranII.NativeOriginalPhysicalVeryGeneralNefTransport.actual_native_original_physical_very_general_nef_transport
      k₀ k K p₀ π b Hb r s f hr H₀ H N qF hGF hF hDistinctF e mF hMF hSF hCartF
  refine ⟨g,U,hPB,hSurj,hU,hCount,hDense,hExists,?_⟩
  intro q hq hOpen m I
  obtain ⟨hDistinct,hbase,hCart,hVG⟩ := hAll q hq hOpen
  refine ⟨hDistinct,hbase,hCart,?_⟩
  intro D₀ nV n D hNef
  refine hVG D₀ n
    (ActualNativeRealClosedCurveTest k (branch none).ground
      ((branch none).classAt D₀ nV n) (fun x => 0 < x))
    (fun i => ActualNativeRealClosedCurveTest k (branch (some i)).ground
      ((branch (some i)).classAt D₀ nV n) (fun x => 0 < x)) ?_
  intro C p _ _ _ c _ hc hDim
  simpa only [actual_native_real_pic_pullback_comp,LinearMap.comp_apply] using
    (hNumeric D₀ nV n hNef (C := C) p c hc hDim)

end
end BiranII.NativeSamePhysicalBranchVGDetector
