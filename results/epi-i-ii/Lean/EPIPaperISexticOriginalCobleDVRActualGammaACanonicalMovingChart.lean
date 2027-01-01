import EPIPaperISexticOriginalCobleActualGammaCanonicalAQuotientBridge
import EPIPaperISexticOriginalCobleDVRSecondSelectedSections

/-! All of the true Γ_A sits in one relative first native Rees chart:
lift the old conductor denominator whose literal normalized image is P. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleGammaConormalAChart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev F := originalCobleAffineNormalizationFromPlane K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev B := originalCobleDVRMarkedReesGradedCut K v
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t (1 : Plane K)
private abbrev U (t : actualReesIndex (J K v)) := originalCobleDVRSelectedGluedAffineOpen K v t 1

theorem originalCobleDVRActualGammaA_entire_canonical_moving_conductor_chart :
    ∃ (s : actualReesIndex (I K)) (t : actualReesIndex (J K v)),
      F K s.val = actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K) ∧
      F K s.val ≠ 0 ∧
      (I K).map (F K) = Ideal.span (Set.singleton (F K s.val)) ∧
      (ρ K) t.val = s.val ∧ B K v (d K v t) = actualReesMonomial (I K) s ∧
      originalCobleDVRSecondCenterInclusion K v ⁻¹ᵁ (U K v t).val =
        (originalCobleGammaConormalAChart K).opensRange := by
  obtain ⟨s,hs,hn,hp⟩ := originalCobleOldCenter_has_literal_twenty_factor_index K
  obtain ⟨t,ht⟩ := originalCobleDVRSelectedIndex_lift K v s
  let j := originalCobleDVRFirstLeft K v
  let j₀ := originalCobleOldLeftEmbedding K
  let u := originalCobleDVROldToFirst K v
  let a := originalCobleOldReesAffineToLeft K s
  let q := originalCobleOldReesAffineToGlued K s
  let g := originalCobleGammaConormalAChart K
  let i := originalCobleActualStrictTransformInclusion K
  let M := actualReesMonomial (I K) s
  let V := Proj.basicOpen (reesAlgebra.grade (J K v)) (d K v t)
  let C := originalCobleDVRMarkedProjCut K v
  let _ : IsOpenImmersion j := originalCobleDVRSelectedFirstLeft_openImmersion K v
  let _ : IsOpenImmersion j₀ := originalCobleOldLeftEmbedding_isOpenImmersion K
  let _ : IsOpenImmersion a := by
    change IsOpenImmersion (Proj.awayι (ReesG (I K)) M
      (reesAlgebra.monomialDegreeOne_mem_grade s.property.1) Nat.zero_lt_one)
    infer_instance
  have hd : B K v (d K v t) = M := by
    have h := originalCobleDVRSelectedReesDenominator_cut K v t 1 s 1 ht (map_one (ρ K))
    change B K v (d K v t) = algebraMap (Poly₂ K) (reesAlgebra (I K)) 1 * M at h
    simpa only [map_one,one_mul] using h
  have ha : a.opensRange = Proj.basicOpen (ReesG (I K)) M :=
    Proj.opensRange_awayι (ReesG (I K)) M
      (reesAlgebra.monomialDegreeOne_mem_grade s.property.1) Nat.zero_lt_one
  have hV : C ⁻¹ᵁ V = a.opensRange := by
    have h₀ : C ⁻¹ᵁ V = Proj.basicOpen (ReesG (I K)) (B K v (d K v t)) := by
      unfold C originalCobleDVRMarkedProjCut
      exact Proj.map_preimage_basicOpen _ _ _
    exact h₀.trans ((congrArg (Proj.basicOpen (ReesG (I K))) hd).trans ha.symm)
  have hPB : IsPullback C j₀ j u := originalCobleDVROldToFirst_left_chart K v
  have hU : u ⁻¹ᵁ (U K v t).val = q.opensRange :=
    (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hPB V).symm.trans
      ((congrArg (fun W => j₀ ''ᵁ W) hV).trans (Scheme.Hom.opensRange_comp a j₀).symm)
  have hΓ : i ⁻¹ᵁ q.opensRange = g.opensRange := by
    have hPb := originalCobleActualGammaCanonicalA_native_carte K s hn hp
    have hset := Scheme.image_preimage_eq_of_isPullback hPb
      (Set.univ : Set (Spec (CommRingCat.of (actualReesChart (I K) s))))
    apply TopologicalSpace.Opens.ext
    change i.base ⁻¹' Set.range q.base = Set.range g.base
    simpa only [Set.preimage_univ,Set.image_univ] using hset.symm
  refine ⟨s,t,hs,hn,hp,ht,hd,?_⟩
  change (i ≫ u) ⁻¹ᵁ (U K v t).val = _
  exact (Scheme.Hom.comp_preimage i u _).trans ((congrArg (fun z => i ⁻¹ᵁ z) hU).trans hΓ)

end EPIPaperISexticProj.E0AlgebraicSpecialization
