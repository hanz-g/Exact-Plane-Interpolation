import EPIPaperISexticOriginalCobleActualEiWeightedChartAmbientGenerators
import EPIPaperISexticOriginalCobleDVRSecondEiCofinalBranchRefinement

/-! Choose a true cofinal chart at the original marked contact with
both prescribed physical ambient generators AND the literal
restrictions of both actual extending frames. No arbitrary choices
of frame units survive into the common physical branch chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback
open EPI.ActualAffinePolynomialCommonRefinement EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev C (i : Fin 10) (d q t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d q t
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t

theorem exists_original_coble_actual_Ei_weighted_framed_chart_with_prescribed_ambient_data
    (i : Fin 10) (d q t : ℕ) (T : (Y K v).affineOpens) (x : E K i)
    (hx : originalCobleActualEiToSecond K v i x ∈ T.val)
    (u₀ w₀ : Γ(Y K v,T.val))
    (hu : (J K v).ideal T = Ideal.span {u₀}) (hw : (V K v).ideal T = Ideal.span {w₀})
    (a : O T.val.toScheme ≅ (A K v t).restrict T.val.ι)
    (b : O T.val.toScheme ≅ (B K v d q).restrict T.val.ι) :
    ∃ (r : C K v i d q t) (hT : r.chart.A.val ≤ T.val),
      originalCobleActualEiToSecond K v i x ∈ r.chart.A.val ∧
      r.chart.radius = (Y K v).presheaf.map (homOfLE hT).op u₀ ∧
      r.chart.oldEquation = (Y K v).presheaf.map (homOfLE hT).op w₀ ∧
      r.sourceFrame = nativeDirectSubopenFrame hT (A K v t) a ∧
      r.targetFrame = nativeDirectSubopenFrame hT (B K v d q) b := by
  obtain ⟨r,hT,hr⟩ := exists_original_coble_actual_Ei_weighted_chart K v i T.val x hx
  let c := originalCobleActualEiWeightedChartWithAmbientGenerators K v i r T hT u₀ w₀ hu hw
  let a' := nativeDirectSubopenFrame hT (A K v t) a
  let b' := nativeDirectSubopenFrame hT (B K v d q) b
  let R : C K v i d q t := ⟨c,a',b'⟩
  exact ⟨R,hT,hr,rfl,rfl,rfl,rfl⟩

theorem exists_original_coble_actual_Ei_cofinal_branch_refinement_with_prescribed_ambient_data
    (i : Fin 10) (d t : ℕ) (P₀ : P K v d t) (T : (Y K v).affineOpens)
    (x : PrimeSpectrum (WChartRing K)) (y : E K i) (D : WChartRing K)
    (hx : originalCobleActualWPolynomialFullToSecond K v d t P₀ x = originalCobleActualEiToSecond K v i y)
    (hy : originalCobleActualEiToSecond K v i y ∈ T.val) (hD : x ∈ PrimeSpectrum.basicOpen D)
    (u₀ w₀ : Γ(Y K v,T.val))
    (hu : (J K v).ideal T = Ideal.span {u₀}) (hw : (V K v).ideal T = Ideal.span {w₀})
    (a : O T.val.toScheme ≅ (A K v t).restrict T.val.ι)
    (b : O T.val.toScheme ≅ (B K v d (d/6)).restrict T.val.ι) :
    ∃ r : OriginalCobleActualEiCofinalBranchRefinement K v i d t P₀ T.val x D,
      r.r.chart.radius = (Y K v).presheaf.map (homOfLE r.leT).op u₀ ∧
      r.r.chart.oldEquation = (Y K v).presheaf.map (homOfLE r.leT).op w₀ ∧
      r.r.sourceFrame = nativeDirectSubopenFrame r.leT (A K v t) a ∧
      r.r.targetFrame = nativeDirectSubopenFrame r.leT (B K v d (d/6)) b := by
  obtain ⟨r,hT,hr,hU,hW,hA,hB⟩ :=
    exists_original_coble_actual_Ei_weighted_framed_chart_with_prescribed_ambient_data
      K v i d (d/6) t T y hy u₀ w₀ hu hw a b
  obtain ⟨data⟩ := actual_principal_refinement_with_old_denominator
    (originalCobleActualWPolynomialFullToSecond K v d t P₀) x r.chart.A.val (hx.symm ▸ hr) D hD
  exact ⟨⟨r,hT,data⟩,hU,hW,hA,hB⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
