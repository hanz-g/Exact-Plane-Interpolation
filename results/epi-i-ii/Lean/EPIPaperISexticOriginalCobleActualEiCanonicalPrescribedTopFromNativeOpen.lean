import EPIPaperISexticOriginalCobleWCanonicalFiniteNativeCalibratedOpenFieldPacket
import EPIPaperISexticOriginalCobleActualEulerPrescribedContactCommonOpenFieldArrow
import EPIPaperISexticOriginalCobleActualEiCofinalTopFromNativeCalibratedOpen
import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueCanonicalPBaseOpenLe

/-! The original canonical contact top and SAME residue, with
    x,hx,hu,e,he still variables rather than a fixed G record.
    The actual local factors already verified in the old native
    local-factors theorem supply hr,hw,hRad,hSlope. Use the single
    geometric common-open field arrow and one actual native
    calibrated section; the strict variable calibrated-open top
    then yields the original physical polynomial coefficient.
    No raw ratio, fixed source comparison or hTop premise. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualAffineRefinementCoefficientNaturality EPI.ActualNativeAmbientHomCoefficientOverlap
open EPI.ActualNativeLaurentChartReadback EPI.ActualFieldPointRestrictScalar
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open EPI.ActualOpenModuleFrame EPI.ActualAffineChartGlobalCoordinates
open EPIPaperI.CobleSecondBlowupChart EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev Y₀ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev F₀ := originalCobleDVRFirstGlued K (v K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev y := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev Z₀ := Proj.basicOpen (grade K) (coordZ K)
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev V' := originalCobleActualGammaABinaryPhysicalOpen K (A₀ K)
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev u := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K)
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B₀ (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev p₀ : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev P₀ (d t : ℕ) := originalCobleWCanonicalActualFramedPolynomialCell K d t p₀
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D
private abbrev D₀ (d : ℕ) (x : F₀ K) (hx : x ∈ (U K).val) :=
  originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx

private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev hT₁ : (T K).val≤T₁ K :=
  (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K) (Q K).s).ge
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev fE (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev C (i : Fin 10) (d t : ℕ) (b : Bool) :=
  originalCobleActualEulerPrescribedContactRefinement K d t (P₀ K d t) b i
private abbrev idx (b : Bool) (i : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
private abbrev a (b : Bool) (i : Fin 10) := originalCobleEulerAllBranchParameter K (idx b i)
private abbrev pt (b : Bool) (i : Fin 10) := originalCobleGammaAOrderedContactToExceptional K (idx b i)
private abbrev den (b : Bool) (i : Fin 10) := originalCobleActualEulerBranchDenominator K (idx b i)
private abbrev z₀ : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩
private abbrev Hb (b : Bool) (i : Fin 10) := paramPolynomial (RingHom.id K) (a K b i) (formA K)
private abbrev ell (d : ℕ) := originalCobleActualPlaneCutXzeroScalar K d

theorem original_coble_actual_Ei_canonical_prescribed_top_from_native_finite_open_and_local_factors
    (i : Fin 10) (d t : ℕ) (b : Bool)
    (x : F₀ K) (hx : x∈(U K).val) (hu : IsRegular (u K))
    (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K=originalCobleGammaConormalAChart K)
    (r : C K i d t b)
    (ha : r.r.sourceFrame=nativeDirectSubopenFrame (r.leT.trans (hT₁ K)) (A K t)
      (originalCobleActualSecondRawPhysicalSourceFrame K (A₀ K) hu (Q K).s t))
    (hb : r.r.targetFrame=nativeDirectSubopenFrame (r.leT.trans (hT₁ K)) (B₀ K d)
      (originalCobleActualSecondGammaAFiniteRawTargetFrame K d x hx))
    (hD : branchPointEval K (a K b i) r.data.d≠0)
    (rad slope : (L K r.data.d)ˣ) (m : A K t ⟶ B₀ K d)
    (c : ℕ→Γ(Y₀ K,r.r.chart.A.val))
    (hc : originalCobleActualEiWeightedLocalCoefficient K (v K) i d (d/6) t m r.r -
      homogeneousWeightLift r.r.chart.radius r.r.chart.oldEquation t c ∈
        weightIdeal r.r.chart.radius r.r.chart.oldEquation (t+1))
    (hr : originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.radius =
      algebraMap (H K) (L K r.data.d) (Y K-Polynomial.C (Polynomial.C (a K b i)))*↑rad)
    (hw : originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.oldEquation =
      algebraMap (H K) (L K r.data.d) (Z K-(Y K)^2)*↑slope)
    (hRad : branchLocalPointEval K (a K b i) r.data.d hD ↑rad =
      (originalCobleEulerAllBranchPolynomial K).derivative.eval (a K b i))
    (hSlope : branchLocalPointEval K (a K b i) r.data.d hD ↑slope=1) :
    let R := r.r.chart.A.val
    let V := fE K i ⁻¹ᵁ R
    let F := originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t) ((AW K).map m)
    ∃ hV : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ V,
      ∀ k : Fin (t/2+1),
        (PowerSeries.coeff t (branchSeriesMap K (a K b i) F)).coeff k.val =
        (ell K d*(Hb K b i)^d)*
        actualFieldPointOpenCoeff (pt K b i) V hV
          (originalCobleActualEiWeightedResidueRead K (v K) i r.r.chart (c k.val))*
        (originalCobleEulerAllBranchPolynomial K).derivative.eval (a K b i)^(t-2*k.val) := by
  let P := P₀ K d t
  let W' := (D₀ K d x hx).physical
  let hT := r.leT.trans (hT₁ K)
  let af := originalCobleActualSecondRawPhysicalSourceFrame K (A₀ K) hu (Q K).s t
  let bf := originalCobleActualSecondGammaAFiniteRawTargetFrame K d x hx
  let hP := original_Coble_W_canonical_actual_framed_polynomial_cell_arrow K d t p₀
  have hInter : W'=P.U ⊓ (f K)⁻¹ᵁ (T₁ K) :=
    original_coble_actual_GammaA_canonical_finite_physical_open_eq K d t x hx
  obtain ⟨g,hAffine,hCommon,hPt,_⟩ :=
    exists_original_coble_actual_Euler_prescribed_contact_same_native_common_open_and_field_arrow
      K d t P hP e he b i r (T₁ K) hT W' hInter
  have hU : P.U≤(y K)⁻¹ᵁ Z₀ K :=
    Stage16NativeContactReadback.stage16CanonicalPBaseOpenLe K d t
  obtain ⟨κ,hκ,hCal,hEval⟩ := original_Coble_W_canonical_finite_native_calibrated_open_field_packet
    K d t x hx hu e he r.data.d (a K b i) hD g hAffine hU m
  have hne : ell K d*((a K b i)^2)^d≠0 :=
    mul_ne_zero (original_Coble_actual_plane_cut_Xzero_scalar_ne K d)
      (pow_ne_zero _ (pow_ne_zero _ (originalCobleOppositeBranchParameter_ne_zero K (idx b i))))
  obtain ⟨hB,hTop⟩ := original_coble_actual_Ei_cofinal_top_and_same_residue_from_native_calibrated_open
    K (v K) i d t P (T K).val (a K b i) (ell K d*((a K b i)^2)^d)
    ((originalCobleEulerAllBranchPolynomial K).derivative.eval (a K b i)) hne (z₀ K) (den K b i)
    r (pt K b i) hPt hD (T₁ K) hT af bf ha hb W'
    (D₀ K d x hx).inCell (D₀ K d x hx).inNative g hCommon hAffine rad slope m κ hκ hCal hEval
    c hc hr hw hRad hSlope
  have hH : Hb K b i=(a K b i)^2 := original_coble_actual_Euler_branch_formA_square K (idx b i)
  refine ⟨hB,fun k => ?_⟩
  simpa only [hH] using hTop k

end EPIPaperISexticProj.E0AlgebraicSpecialization
