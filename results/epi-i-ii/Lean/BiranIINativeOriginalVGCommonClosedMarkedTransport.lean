import BiranIINativeOriginalCountableModelVG
import BiranIINativeCommonClosedOrderedMarkedTransport

/-! The actual chosen countable model and the exact original generic
configuration qF supply one common dense very-general family on the
very same original ordered surface. Every actual field marking in
this family is compared to the same geometric qF model over the
common algebraically closed field Ω, by an actual base-fixing field
automorphism and literal Cartier marked blowup isomorphisms.
The target projection is explicitly the original marked map followed
by b, not an alternative point roster. No all-line invariance or
closed-curve-degree conclusion is asserted. -/
namespace BiranII.NativeOriginalVGCommonClosedMarkedTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeUniversalOrderedBlowup
open EPI.NativeOrderedCountableConfiguration
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_vg_common_closed_marked_transport
    (k K F Ω : Type u) [Field k] [Countable k]
    [Field K] [Uncountable K] [IsAlgClosed K] [Field F]
    [Field Ω] [IsAlgClosed Ω] [Algebra k K] [Algebra k F] [Algebra k Ω]
    (iF : F →ₐ[k] Ω) (iK : K →ₐ[k] Ω)
    {Y₀ Y : Scheme.{u}} (p₀ : Y₀ ⟶ Spec (.of k)) (p : Y ⟶ Spec (.of K))
    [GeometricallyIntegral p₀] [LocallyOfFiniteType p₀] [IsSeparated p₀]
    [GeometricallyIntegral p] [LocallyOfFiniteType p] [IsSeparated p]
    (b : Y ⟶ Y₀) (H : IsPullback b p p₀ (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (n : ℕ) (qF : Spec (.of F) ⟶ orderedPower p₀ n)
    (hGF : qF ≫ orderedGround p₀ n = Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (hF : qF (genericPoint (Spec (.of F))) = (by
      let _ : IsIntegral (orderedPower p₀ n) := actual_orderedPower_integral k p₀ n
      exact genericPoint (orderedPower p₀ n)))
    (hDistinctF : qF (genericPoint (Spec (.of F))) ∈ orderedDistinctOpen p₀ n) :
    let aF := Spec.map (CommRingCat.ofHom iF.toRingHom)
    let aK := Spec.map (CommRingCat.ofHom iK.toRingHom)
    let tF := aF ≫ qF
    ∃ (g : orderedPower p n ⟶ orderedPower p₀ n)
      (U : (orderedPower p₀ n).Opens),
      IsPullback g (orderedGround p n) (orderedGround p₀ n)
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
      Function.Surjective g ∧ IsAffineOpen U ∧
      Countable {f : Γ(orderedPower p₀ n,U) // f ≠ 0} ∧
      (∀ d : {f : Γ(orderedPower p₀ n,U) // f ≠ 0},
        Dense (↑(g ⁻¹ᵁ (orderedPower p₀ n).basicOpen d.1) : Set (orderedPower p n))) ∧
      (∀ W : (orderedPower p n).Opens, W ≠ ⊥ →
        ∃ q : Spec (.of K) ⟶ orderedPower p n,
          q ≫ orderedGround p n = 𝟙 _ ∧
          q (IsLocalRing.closedPoint K) ∈ W ∧
          ∀ d : {f : Γ(orderedPower p₀ n,U) // f ≠ 0},
            q (IsLocalRing.closedPoint K) ∈ g ⁻¹ᵁ (orderedPower p₀ n).basicOpen d.1) ∧
      (∀ q : Spec (.of K) ⟶ orderedPower p n, q ≫ orderedGround p n = 𝟙 _ →
        (∀ d : {f : Γ(orderedPower p₀ n,U) // f ≠ 0},
          q (IsLocalRing.closedPoint K) ∈ g ⁻¹ᵁ (orderedPower p₀ n).basicOpen d.1) →
        let qK := q ≫ g
        let tK := aK ≫ qK
        let X := orderedConfigurationAmbient p₀ n tF
        let X' := orderedConfigurationAmbient p₀ n tK
        let π := orderedConfigurationAmbientGround p₀ n tF
        let π' := orderedConfigurationAmbientGround p₀ n tK
        let r := orderedConfigurationAmbientOriginal p₀ n tF
        let r' := orderedConfigurationAmbientOriginal p₀ n tK
        let m (j : Fin n) := orderedConfigurationSection p₀ n tF j
        let m' (j : Fin n) := orderedConfigurationSection p₀ n tK j
        let I : X.IdealSheafData := ⨅ j, (m j).ker
        let I' : X'.IdealSheafData := ⨅ j, (m' j).ker
        ∃ (σ : Ω ≃ₐ[k] Ω) (A : X' ≅ X) (B : I'.blowup ≅ I.blowup)
          (hCart : ∀ j, ((m j).ker.comap I.blowupToBase).IsEffectiveCartier)
          (hCart' : ∀ j, ((m' j).ker.comap I'.blowupToBase).IsEffectiveCartier),
          let a := Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)
          qK ≫ orderedGround p₀ n = Spec.map (CommRingCat.ofHom (algebraMap k K)) ∧
          qK (genericPoint (Spec (.of K))) = (by
            let _ : IsIntegral (orderedPower p₀ n) := actual_orderedPower_integral k p₀ n
            exact genericPoint (orderedPower p₀ n)) ∧
          q (genericPoint (Spec (.of K))) ∈ orderedDistinctOpen p n ∧
          qK (genericPoint (Spec (.of K))) ∈ orderedDistinctOpen p₀ n ∧
          tF ≫ orderedGround p₀ n = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ∧
          tK ≫ orderedGround p₀ n = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ∧
          a ≫ tF = tK ∧
          (∀ j, tF ≫ orderedProjection p₀ n j = aF ≫ (qF ≫ orderedProjection p₀ n j)) ∧
          (∀ j, tK ≫ orderedProjection p₀ n j =
            aK ≫ ((q ≫ orderedProjection p n j) ≫ b)) ∧
          IsPullback A.hom π' π a ∧ A.hom ≫ r = r' ∧
          (∀ j, m' j ≫ A.hom = a ≫ m j) ∧
          (∀ j, (m' j).ker = (m j).ker.comap A.hom) ∧
          I' = I.comap A.hom ∧
          IsPullback I'.blowupToBase B.hom A.hom I.blowupToBase ∧
          IsPullback B.hom (I'.blowupToBase ≫ π') (I.blowupToBase ≫ π) a ∧
          B.hom ≫ I.blowupToBase ≫ r = I'.blowupToBase ≫ r' ∧
          (∀ j, ((m j).ker.comap I.blowupToBase).comap B.hom =
            (m' j).ker.comap I'.blowupToBase) ∧
          (∀ j, TauCeti.AlgebraicGeometry.LineBundleClass.pullback B.hom
            (mk (hCart j).toInvertibleSheaf) = mk (hCart' j).toInvertibleSheaf)) := by
  classical
  intro aF aK tF
  obtain ⟨g,U,hPB,hS,hU,hC,hDense,hExists,hAll⟩ :=
    BiranII.NativeOriginalCountableModelVG.actual_native_original_countable_model_vg
      k K F p₀ p b H n qF hF hDistinctF
  refine ⟨g,U,hPB,hS,hU,hC,hDense,hExists,?_⟩
  intro q hq hOpen qK tK X X' π π' r r' m m' I I'
  obtain ⟨hGK,hK,hD,hKD,hProj⟩ := hAll q hq hOpen
  obtain ⟨σ,A,B,hCart,hCart',hTF,hTK,hEq,hPF,hPK,hP,hR,hM,hKer,hI,hBl,hTot,hX,hEx,hCls⟩ :=
    BiranII.NativeCommonClosedOrderedMarkedTransport.actual_native_common_closed_ordered_marked_transport
      k K F Ω iF iK p₀ n qF qK hGF hGK hF hK hDistinctF
  refine ⟨σ,A,B,hCart,hCart',hGK,hK,hD,hKD,hTF,hTK,hEq,hPF,?_,hP,hR,hM,hKer,hI,
    hBl,hTot,hX,hEx,hCls⟩
  intro j
  exact (hPK j).trans (congrArg (fun z => aK ≫ z) (hProj j))

end
end BiranII.NativeOriginalVGCommonClosedMarkedTransport
