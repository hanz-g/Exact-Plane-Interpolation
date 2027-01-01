import EPIPaperISexticOriginalCobleDVRSecondEiCofinalAlphaValue
import EPIPaperISexticOriginalCobleOrderedContactCubicCoefficient
import EPIPaperISexticOriginalCobleCubicNodeValueNormalized
import EPIActualFieldPointOpenPullbackCoeff
import EPIPaperISexticOriginalCobleDVRSecondOldCofinalFirstSection
import EPIPaperISexticOriginalCobleDVRActualGammaAOldResidualSameFrame
import EPIPaperISexticOriginalCobleDVRSecondActualEulerWeightAtOrderedMark

/-! The actual cofinal field-point residue simultaneously reads
the α and cubic C coefficients on the very same ordered original
E_i contact. The denominator is the actual physical plane A-frame.
No comparison to a merely isomorphic residue field is used. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPI.ActualAffinePolynomialCommonRefinement EPI.ActualFieldPointRestrictScalar
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j₀ := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev Y := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev i (b : Bool) (k : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder k)
private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev D (b : Bool) (k : Fin 10) := originalCobleActualEulerBranchDenominator K (i b k)
private abbrev z : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩
private abbrev p_b (b : Bool) (k : Fin 10) := originalCobleGammaAOrderedContactToExceptional K (i b k)
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K (v K) d t
private abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
private abbrev H (b : Bool) (k : Fin 10) := paramPolynomial (RingHom.id K) (a K (i b k)) (formA K)
private abbrev g (e : C₀ K ≃+* SrcA K) (b : Bool) (k : Fin 10) :=
  originalCobleDVRActualEulerBranchAmbientOpenArrow K (A₀ K) (Q K) e (i b k)
private abbrev hT := original_Coble_actual_GammaA_corrected_g_over_first_open K (A₀ K) (Q K)
private abbrev rType (d t : ℕ) (P₀ : P K d t) (b : Bool) (k : Fin 10) :=
  OriginalCobleActualEiCofinalBranchRefinement K (v K) k d t P₀ (T K).val
    (Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k)))) (z K)) (D K b k)

theorem original_coble_actual_Ei_cofinal_alpha_cubic_contact_values
    (d t : ℕ) (P₀ : P K d t)
    (hP : P₀.affine.inv≫P₀.U.ι=originalCobleDVRSecondActualEulerPolynomialCell K 1 0)
    (e : C₀ K ≃+* SrcA K) (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j₀ K=originalCobleGammaConormalAChart K)
    (b : Bool) (k : Fin 10) (r : rType K d t P₀ b k)
    (hg : g K e b k≫(T K).val.ι=localizationArrow (D K b k)≫originalCobleActualWPolynomialFullToSecond K (v K) d t P₀)
    (hD' : branchPointEval K (a K (i b k)) r.data.d≠0)
    (c : planeGrade K 3) (κ : K)
    (hc : originalCobleCubicDehomPullback K c =
      Polynomial.C κ * originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder k))
    (hB : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(p_b K b k)⁻¹ᵁ (f K k ⁻¹ᵁ r.r.chart.A.val)) :
    let R := r.r.chart.A.val
    let V := j K ⁻¹ᵁ R
    let W := f K k ⁻¹ᵁ R
    let hR := r.leT.trans (hT K)
    let hPlane := (original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K) R hR).trans
      (originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K))
    let η := actualFieldPointOpenCoeff (p_b K b k) W hB
    η ((p K k).app V ((j K).app R ((π K).appLE (U K).val R hR (α K))))=(H K b k)^6 ∧
    η ((p K k).app V (originalCobleOldPulledCubicCoefficient K c 0 V hPlane))=
      κ * (originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder k)).eval (a K (i b k))/(H K b k)^3 := by
  let R := r.r.chart.A.val
  let V := j K ⁻¹ᵁ R
  let W := f K k ⁻¹ᵁ R
  let hR := r.leT.trans (hT K)
  let hPlane := (original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K) R hR).trans
    (originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K))
  let η := actualFieldPointOpenCoeff (p_b K b k) W hB
  let aR := (π K).appLE (U K).val R hR (α K)
  let hFull := original_coble_actual_Euler_framed_finite_chart_full_arrow K d t P₀ hP
  have hPt : Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k))))≫
      originalCobleActualWPolynomialFullToSecond K (v K) d t P₀ = p_b K b k≫f K k :=
    (congrArg (Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k))))≫·) hFull).trans
      (originalCobleDVRActualEulerBranchPolynomialPoint_over_old_contact K e b k he)
  obtain ⟨hB',hRes⟩ := original_coble_actual_Ei_cofinal_contact_residue K (v K) k d t P₀ (T K).val
    (a K (i b k)) (z K) (D K b k) r (p_b K b k) hPt hD'
  have ha := original_coble_actual_Ei_cofinal_alpha_value K d t P₀ e he b k r hg hD'
  have hA : (p K k).app V ((j K).app R aR) =
      originalCobleActualEiWeightedResidueRead K (v K) k r.r.chart aR :=
    (r.r.chart.residue_on_coeff aR).symm
  have hh : H K b k=(a K (i b k))^2 := param_A _ _
  refine ⟨?_,?_⟩
  · calc
      _ = η (originalCobleActualEiWeightedResidueRead K (v K) k r.r.chart aR) := congrArg η hA
      _ = branchLocalPointEval K (a K (i b k)) r.data.d hD'
          (originalCobleActualEiCommonWChartRingMap K r.data.d R r.data.f aR) := (hRes aR).symm
      _ = (a K (i b k))^12 := ha
      _ = (H K b k)^6 := (pow_mul _ 2 6).trans (congrArg (·^6) hh.symm)
  · have hOld := actual_field_point_open_pulled_coeff (p_b K b k) (p K k) V hB
      (originalCobleOldPulledCubicCoefficient K c 0 V hPlane)
    exact hOld.trans ((original_coble_actual_ordered_contact_cubic_coefficient K k b c V hPlane hB).trans
      (original_coble_actual_chosen_cubic_node_value_normalized K k b c κ hc))

end EPIPaperISexticProj.E0AlgebraicSpecialization
