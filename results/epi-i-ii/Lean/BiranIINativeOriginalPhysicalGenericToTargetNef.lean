import BiranIINativeGivenPhysicalMarkedNefTransport
import BiranIINativePhysicalMarkedPairConjugacy
import BiranIINativeGivenPhysicalTargetNefDescent

/-! The actual geometric generic source marking and the original target
marking are on the same physical P and same given common countable model.
The unique physical target lift, actual marked semilinear comparison,
all-real untwisted transport and actual target field descent are composed.
No line-spread, class-pullback, target Cartier, or target hInv assumption. -/
namespace BiranII.NativeOriginalPhysicalGenericToTargetNef
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'

theorem actual_native_original_physical_generic_to_target_nef
    (k₀ k K : Type u) [Field k₀] [IsAlgClosed k₀] [Field k] [IsAlgClosed k]
    [Field K] [Algebra k₀ K] [Algebra k K]
    (σ : K ≃ₐ[k₀] K) {Y₀ Y P : Scheme.{u}}
    (p₀ : Y₀ ⟶ Spec (CommRingCat.of k₀)) [IsProper p₀]
    (π : Y ⟶ Spec (CommRingCat.of k)) [IsProper π]
    (b : Y ⟶ Y₀) (r : P ⟶ Y₀) (s : P ⟶ Spec (CommRingCat.of K))
    (f : P ⟶ Y) (hr : r = f ≫ b)
    (H₀ : IsPullback r s p₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ K))))
    (H : IsPullback f s π (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (N : ℕ) (tF tK : Spec (CommRingCat.of K) ⟶ orderedPower p₀ N)
    (hGF : tF ≫ orderedGround p₀ N = Spec.map (CommRingCat.ofHom (algebraMap k₀ K)))
    (hGK : tK ≫ orderedGround p₀ N = Spec.map (CommRingCat.ofHom (algebraMap k₀ K)))
    (hDistinctF : ∀ x : Spec (CommRingCat.of K), tF x ∈ orderedDistinctOpen p₀ N)
    (hσ : Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ tF = tK)
    {ι : Type w} {Marks : ι → Type w'} [Fintype (Σ i, Marks i)]
    (e : Fin N ≃ (Σ i, Marks i))
    (mF : (Σ i, Marks i) → (Spec (CommRingCat.of K) ⟶ P))
    (hMF : ∀ a, mF a ≫ r = tF ≫ orderedProjection p₀ N (e.symm a))
    (hSF : ∀ a, mF a ≫ s = 𝟙 _)
    (m : (Σ i, Marks i) → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ a, m a ≫ π = 𝟙 _) (hDistinct : Function.Injective m)
    (hTK : ∀ a, tK ≫ orderedProjection p₀ N (e.symm a) =
      (Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ m a) ≫ b) :
    let _a := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let I : Y.IdealSheafData := ⨅ a, (m a).ker
    let JF : P.IdealSheafData := ⨅ a, (mF a).ker
    ∀ (hCartF : ∀ a, ((mF a).ker.comap JF.blowupToBase).IsEffectiveCartier),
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
                ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk (hCart ⟨i,a⟩).toInvertibleSheaf)) = 0 := by
  classical
  intro a I JF hCartF
  obtain ⟨hCart,mK,hI,hCartK,hMarks,_hd,_hUnique,_hBl,_hTot,_hB,_hEx,_hCls,hDescent⟩ :=
    BiranII.NativeGivenPhysicalTargetNefDescent.actual_native_given_physical_target_nef_descent
      k K π s f H m hbase hDistinct
  let JK : P.IdealSheafData := ⨅ a, (mK a).ker
  have hMK (i : Σ i, Marks i) :
      mK i ≫ r = tK ≫ orderedProjection p₀ N (e.symm i) := by
    calc
      _ = mK i ≫ (f ≫ b) := congrArg (mK i ≫ ·) hr
      _ = (mK i ≫ f) ≫ b := (Category.assoc _ _ _).symm
      _ = (a ≫ m i) ≫ b := congrArg (· ≫ b) (hMarks i).1
      _ = _ := (hTK i).symm
  obtain ⟨τ,B,_hCF,_hCK,hτX,hτK,_hMark,_hKer,_hJ,_hPB,hBase,hGround,_hGroundPB,hE⟩ :=
    BiranII.NativePhysicalMarkedPairConjugacy.actual_native_physical_marked_pair_conjugacy
      k₀ K σ p₀ N tF tK hGF hGK hDistinctF hσ r s H₀ (Σ i, Marks i) e
      mF mK hMF hMK hSF (fun i => (hMarks i).2.1)
  have hE' : ∀ i, LineBundleClass.pullback B.hom
      (mk (hCartF i).toInvertibleSheaf) = mk (hCartK i).toInvertibleSheaf := hE
  refine ⟨hCart,?_⟩
  intro D₀ n D DF OldStrict InnerStrict hSource
  -- The detector is transported to the unique actual lifted target on
  -- the SAME P and its true marked blowup. Then descend to the original k.
  apply (hDescent D₀ n).2 OldStrict InnerStrict
  intro C p _hInt _hProper _hRel g _hClosed hGroundCurve hDimCurve
  exact BiranII.NativeGivenPhysicalMarkedNefTransport.actual_native_given_physical_marked_nef_transport
      k₀ K σ p₀ r s H₀ τ hτX hτK B
      (JF.blowupToBase ≫ s) (JK.blowupToBase ≫ s)
      JF.blowupToBase JK.blowupToBase hGround hBase rfl
      (fun i => mk (hCartF i).toInvertibleSheaf)
      (fun i => mk (hCartK i).toInvertibleSheaf) hE'
      (nativeRealPicPullback f D₀) n OldStrict InnerStrict hSource
      (C := C) p g hGroundCurve hDimCurve

end
end BiranII.NativeOriginalPhysicalGenericToTargetNef
