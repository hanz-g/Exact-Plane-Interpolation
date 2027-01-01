import BiranIINativeOriginalPhysicalGenericToTargetNef
import BiranIINativeOriginalVGCommonClosedMarkedTransport

/-! On the actual original ordered surface, a single generic marking over
the given common geometric field and its actual original Cartesian surface
suffice for one coefficient-independent countable dense very-general
family. Every target marking is the actual ordered projection of that
point, reindexed by the original labels. The source and target numerical
clauses are EXACTLY the three actual curve detectors. This is a native
consumer of the already-proved generic source detector, not a reproof of
the chosen quadratic family or its specialization. -/
namespace BiranII.NativeOriginalPhysicalVeryGeneralNefTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeUniversalOrderedBlowup EPI.NativeOrderedCountableConfiguration
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'

theorem actual_native_original_physical_very_general_nef_transport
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
    (hSF : ∀ a, mF a ≫ s = 𝟙 _) :
    let JF : P.IdealSheafData := ⨅ a, (mF a).ker
    ∀ (hCartF : ∀ a, ((mF a).ker.comap JF.blowupToBase).IsEffectiveCartier),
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
              ∀ (D₀ : NativeRealPic Y) (n : (Σ i, Marks i) → ℝ),
                let D : NativeRealPic I.blowup :=
                  nativeRealPicPullback I.blowupToBase D₀ +
                    ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (mk (hCart a).toInvertibleSheaf)
                let DF : NativeRealPic JF.blowup :=
                  nativeRealPicPullback JF.blowupToBase (nativeRealPicPullback f D₀) +
                    ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (mk (hCartF a).toInvertibleSheaf)
                ∀ (OldStrict : Prop) (InnerStrict : ι → Prop),
                (∀ {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of K))
                  [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
                  (g : C ⟶ JF.blowup) [IsClosedImmersion g],
                  g ≫ JF.blowupToBase ≫ s = p → topologicalKrullDim C = 1 →
                  letI : C.Over (Spec (CommRingCat.of K)) := ⟨p⟩
                  letI : IsProper (C ↘ Spec (CommRingCat.of K)) := inferInstanceAs (IsProper p)
                  letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of K)) :=
                    inferInstanceAs (RelativeDimensionLE 1 p)
                  0 ≤ nativeRealCurveDegree K g DF ∧
                  (OldStrict → (∀ a, 0 < n a) → 0 < nativeRealCurveDegree K g DF) ∧
                  ∀ i : ι, InnerStrict i → nativeRealCurveDegree K g DF = 0 →
                    ∀ a : Marks i, nativeRealCurveDegree K g
                      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk (hCartF ⟨i,a⟩).toInvertibleSheaf)) = 0) →
                ∀ {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of k))
                  [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
                  (g : C ⟶ I.blowup) [IsClosedImmersion g],
                  g ≫ I.blowupToBase ≫ π = p → topologicalKrullDim C = 1 →
                  letI : C.Over (Spec (CommRingCat.of k)) := ⟨p⟩
                  letI : IsProper (C ↘ Spec (CommRingCat.of k)) := inferInstanceAs (IsProper p)
                  letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k)) :=
                    inferInstanceAs (RelativeDimensionLE 1 p)
                  0 ≤ nativeRealCurveDegree k g D ∧
                  (OldStrict → (∀ a, 0 < n a) → 0 < nativeRealCurveDegree k g D) ∧
                  ∀ i : ι, InnerStrict i → nativeRealCurveDegree k g D = 0 →
                    ∀ a : Marks i, nativeRealCurveDegree k g
                      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk (hCart ⟨i,a⟩).toInvertibleSheaf)) = 0) := by
  classical
  intro JF hCartF
  let iF : K →ₐ[k₀] K := AlgHom.id k₀ K
  let iK : k →ₐ[k₀] K := IsScalarTower.toAlgHom k₀ k K
  let aF := Spec.map (CommRingCat.ofHom iF.toRingHom)
  let aK := Spec.map (CommRingCat.ofHom iK.toRingHom)
  let tF := aF ≫ qF
  have hAF : aF = 𝟙 (Spec (CommRingCat.of K)) := Spec.map_id _
  have hAK : aK = Spec.map (CommRingCat.ofHom (algebraMap k K)) := rfl
  have hMF' (a : Σ i, Marks i) : mF a ≫ r =
      tF ≫ orderedProjection p₀ N (e.symm a) := by
    simp only [tF,hAF,Category.id_comp]
    exact hMF a
  have hDF (x : Spec (CommRingCat.of K)) : tF x ∈ orderedDistinctOpen p₀ N := by
    have hd : Function.Injective (fun j => qF ≫ orderedProjection p₀ N j) :=
      (actual_field_point_in_configuration_iff p₀ N qF _).1 hDistinctF
    have hd' : Function.Injective (fun j => tF ≫ orderedProjection p₀ N j) := by
      simpa only [tF,hAF,Category.id_comp] using hd
    exact (actual_field_point_in_configuration_iff p₀ N tF x).2 hd'
  obtain ⟨g,U,hPB,hSurj,hU,hCount,hDense,hExists,hAll⟩ :=
    BiranII.NativeOriginalVGCommonClosedMarkedTransport.actual_native_original_vg_common_closed_marked_transport
      k₀ k K K iF iK p₀ π b Hb N qF hGF hF hDistinctF
  refine ⟨g,U,hPB,hSurj,hU,hCount,hDense,hExists,?_⟩
  intro q hq hOpen m I
  obtain ⟨σ,_A,_B,_hCart,_hCart',_hGK,_hK,hD,_hKD,hTF,hTK,hEq,_hPF,hPK,
    _hP,_hR,_hM,_hKer,_hI,_hBl,_hTot,_hX,_hEx,_hCls⟩ := hAll q hq hOpen
  let tK := aK ≫ (q ≫ g)
  have hbase (a : Σ i, Marks i) : m a ≫ π = 𝟙 _ := by
    change (q ≫ orderedProjection π N (e.symm a)) ≫ π = 𝟙 _
    rw [Category.assoc,orderedProjection_ground,hq]
  have hDistinct : Function.Injective m :=
    ((actual_field_point_in_configuration_iff π N q _).1 hD).comp e.symm.injective
  have hTK' (a : Σ i, Marks i) : tK ≫ orderedProjection p₀ N (e.symm a) =
      (Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ m a) ≫ b := by
    change tK ≫ orderedProjection p₀ N (e.symm a) =
      (Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫
        (q ≫ orderedProjection π N (e.symm a))) ≫ b
    calc
      _ = aK ≫ ((q ≫ orderedProjection π N (e.symm a)) ≫ b) := hPK (e.symm a)
      _ = _ := by simp only [hAK,Category.assoc]
  refine ⟨hDistinct,hbase,?_⟩
  exact BiranII.NativeOriginalPhysicalGenericToTargetNef.actual_native_original_physical_generic_to_target_nef
    k₀ k K σ p₀ π b r s f hr H₀ H N tF tK hTF hTK hDF hEq e mF hMF' hSF
    m hbase hDistinct hTK' hCartF

end
end BiranII.NativeOriginalPhysicalVeryGeneralNefTransport
