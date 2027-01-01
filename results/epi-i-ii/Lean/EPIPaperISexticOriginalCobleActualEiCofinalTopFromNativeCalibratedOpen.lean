import EPIPaperISexticOriginalCobleActualEiCofinalTopFromRawCalibratedRatio
import EPIPaperISexticOriginalCobleActualWRawHomLocalizedPolynomialRatio

/-! The complete native physical top on any true cofinal contact.
    The old calibrated unit and coefficient are the same actual
    section on the same common open V. The localized raw unit is
    obtained from that actual section, rather than assumed or
    chosen separately. Derive the field residue top coefficient
    for every k on the very same native contact. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeAmbientHomCoefficientOverlap EPI.ActualNativeLaurentChartReadback
open EPI.ActualAffineRefinementCoefficientNaturality EPI.ActualFieldPointRestrictScalar
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped AlgebraicGeometry Polynomial BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev w := originalCobleDVRSecondGlobalWToSecond K v
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev O (X : Scheme.{u}) := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_Ei_cofinal_top_and_same_residue_from_native_calibrated_open
    (i : Fin 10) (d t : ℕ) (P₀ : P K v d t) (T : (S₂ K v).Opens)
    (a h Rval : K) (hh : h≠0) (z : Spec (CommRingCat.of K)) (D : H K)
    (r : OriginalCobleActualEiCofinalBranchRefinement K v i d t P₀ T
      (Spec.map (CommRingCat.ofHom (branchPointEval K a)) z) D)
    (p : Spec (CommRingCat.of K) ⟶ E K i)
    (hp : Spec.map (CommRingCat.ofHom (branchPointEval K a))≫
      originalCobleActualWPolynomialFullToSecond K v d t P₀=p≫f K v i)
    (hD : branchPointEval K a r.data.d≠0)
    (U : (S₂ K v).Opens) (hU : r.r.chart.A.val≤U)
    (af : O U.toScheme ≅ (A K v t).restrict U.ι)
    (bf : O U.toScheme ≅ (B K v d).restrict U.ι)
    (ha : r.r.sourceFrame=nativeDirectSubopenFrame hU (A K v t) af)
    (hb : r.r.targetFrame=nativeDirectSubopenFrame hU (B K v d) bf)
    (V : (W K v).Opens) (hPV : V≤P₀.U) (hVU : V≤w K v ⁻¹ᵁ U)
    (gV : Spec (CommRingCat.of (L K r.data.d)) ⟶ V.toScheme)
    (hCommon : r.data.f≫r.r.chart.A.val.ι=(gV≫V.ι)≫w K v)
    (hAffine : gV≫V.ι=(Spec.map (CommRingCat.ofHom
      (algebraMap (H K) (L K r.data.d)))≫P₀.affine.inv)≫P₀.U.ι)
    (rad slope : (L K r.data.d)ˣ) (m : A K v t ⟶ B K v d)
    (κ : Γ(W K v,V)) (hκ : IsUnit κ)
    (hCal : (W K v).presheaf.map (homOfLE hPV).op
      (ambientNativeHomFrameCoefficient ((AW K v).map m) P₀.U P₀.sourceFrame P₀.targetFrame) =
      (w K v).appLE U V hVU (ambientNativeHomFrameCoefficient m U af bf)*κ)
    (hEval : branchLocalPointEval K a r.data.d hD (actualRefinementCoefficient V gV κ)=h)
    (c : ℕ→Γ(S₂ K v,r.r.chart.A.val))
    (hc : originalCobleActualEiWeightedLocalCoefficient K v i d (d/6) t m r.r -
      homogeneousWeightLift r.r.chart.radius r.r.chart.oldEquation t c ∈
        weightIdeal r.r.chart.radius r.r.chart.oldEquation (t+1))
    (hR : originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.radius =
      algebraMap (H K) (L K r.data.d) (Y K-Polynomial.C (Polynomial.C a))*↑rad)
    (hS : originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.oldEquation =
      algebraMap (H K) (L K r.data.d) (Z K-(Y K)^2)*↑slope)
    (hRad : branchLocalPointEval K a r.data.d hD ↑rad=Rval)
    (hSlope : branchLocalPointEval K a r.data.d hD ↑slope=1) :
    ∃ hP : (⊤ : (Spec (CommRingCat.of K)).Opens)≤p⁻¹ᵁ (f K v i ⁻¹ᵁ r.r.chart.A.val),
      ∀ k : Fin (t/2+1),
        (PowerSeries.coeff t (branchSeriesMap K a
            (originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m)))).coeff k.val =
          h*actualFieldPointOpenCoeff p (f K v i ⁻¹ᵁ r.r.chart.A.val) hP
            (originalCobleActualEiWeightedResidueRead K v i r.r.chart (c k.val))*Rval^(t-2*k.val) := by
  obtain ⟨unit,hRatio,hUnit⟩ :=
    original_coble_actual_W_raw_Hom_localized_polynomial_ratio_of_calibrated_open
      K v d t P₀ U r.r.chart.A.val hU V hPV hVU af bf r.data.d a h hD
      r.data.f gV hCommon hAffine m κ hκ hCal hEval
  exact original_coble_actual_Ei_cofinal_top_and_same_residue_from_raw_calibrated_ratio
    K v i d t P₀ T a h Rval hh z D r p hp hD U hU af bf ha hb rad slope unit m c hc
    hR hS hRatio hRad hSlope hUnit

end EPIPaperISexticProj.E0AlgebraicSpecialization
