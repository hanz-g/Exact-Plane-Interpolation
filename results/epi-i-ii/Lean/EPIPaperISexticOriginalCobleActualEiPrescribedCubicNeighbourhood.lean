import EPIPaperISexticOriginalCobleActualEiPrescribedAmbientFramedChart

/-! Choose the same actual physical cofinal chart inside the
inverse image of the prescribed old cubic neighbourhood as well.
The original two native generators and both source/target frames
are unchanged: only an actual smaller open is selected. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback
open EPI.ActualAffinePolynomialCommonRefinement EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K v
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev C (i : Fin 10) (d q t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d q t
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t

theorem exists_original_coble_actual_Ei_cofinal_branch_refinement_with_cubic_neighbourhood
    (i : Fin 10) (d t : ℕ) (P₀ : P K v d t) (T : (Y K v).affineOpens)
    (x : PrimeSpectrum (WChartRing K)) (y : E K i) (D : WChartRing K)
    (hx : originalCobleActualWPolynomialFullToSecond K v d t P₀ x=originalCobleActualEiToSecond K v i y)
    (hy : originalCobleActualEiToSecond K v i y ∈ T.val) (hD : x∈PrimeSpectrum.basicOpen D)
    (U : (S K).Opens) (hU : p K i y∈U)
    (u₀ w₀ : Γ(Y K v,T.val))
    (hu : (J K v).ideal T=Ideal.span {u₀}) (hw : (V K v).ideal T=Ideal.span {w₀})
    (a : O T.val.toScheme ≅ (A K v t).restrict T.val.ι)
    (b : O T.val.toScheme ≅ (B K v d (d/6)).restrict T.val.ι) :
    ∃ r : OriginalCobleActualEiCofinalBranchRefinement K v i d t P₀ T.val x D,
      (j K v)⁻¹ᵁ r.r.chart.A.val≤U ∧
      r.r.chart.radius=(Y K v).presheaf.map (homOfLE r.leT).op u₀ ∧
      r.r.chart.oldEquation=(Y K v).presheaf.map (homOfLE r.leT).op w₀ ∧
      r.r.sourceFrame=nativeDirectSubopenFrame r.leT (A K v t) a ∧
      r.r.targetFrame=nativeDirectSubopenFrame r.leT (B K v d (d/6)) b := by
  let _ : IsClosedImmersion (originalCobleDVRSecondCentralOldInclusion K v) :=
    originalCobleDVRSecondCentralOldInclusion_isClosedImmersion K v
  let _ : IsClosedImmersion (originalCobleDVRSecondCentralToGlobal K v) :=
    MorphismProperty.of_isPullback (originalCobleDVRSecondCentralOverOld_cartesian K v).flip
      (originalCobleDVROldToFirst_isClosedImmersion K v)
  let _ : IsClosedImmersion (j K v) := IsClosedImmersion.comp _ _
  obtain ⟨S',hS',hPre⟩ := (Scheme.Hom.isClosedEmbedding (j K v)).isInducing.isOpen_iff.mp U.isOpen
  let W : (Y K v).Opens := ⟨S',hS'⟩
  have hW : (j K v)⁻¹ᵁ W=U := Opens.ext hPre
  have hyW : originalCobleActualEiToSecond K v i y∈W :=
    (Scheme.Hom.mem_preimage (j K v)).mp (hW.symm ▸ hU)
  obtain ⟨r,hR,hr⟩ := exists_original_coble_actual_Ei_weighted_chart K v i (T.val⊓W) y ⟨hy,hyW⟩
  let hT := hR.trans inf_le_left
  let hU' : (j K v)⁻¹ᵁ r.A.val≤U :=
    ((j K v).preimage_mono (hR.trans inf_le_right)).trans hW.le
  let c := originalCobleActualEiWeightedChartWithAmbientGenerators K v i r T hT u₀ w₀ hu hw
  let a' := nativeDirectSubopenFrame hT (A K v t) a
  let b' := nativeDirectSubopenFrame hT (B K v d (d/6)) b
  let R : C K v i d (d/6) t := ⟨c,a',b'⟩
  obtain ⟨data⟩ := actual_principal_refinement_with_old_denominator
    (originalCobleActualWPolynomialFullToSecond K v d t P₀) x R.chart.A.val (hx.symm ▸ hr) D hD
  exact ⟨⟨R,hT,data⟩,hU',rfl,rfl,rfl,rfl⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
