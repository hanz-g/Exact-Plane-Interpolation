import EPIPaperISexticOriginalCobleDVRSecondEiIndividualPhysicalTopScalarCoefficient
import EPIPaperISexticOriginalCobleActualWeightedLocalHomCoefficientFrameRestrict
import EPIPaperISexticOriginalCobleDVRSecondEiCofinalContactResidue
import EPIActualFieldPointOpenPullbackCoeff

/-! The actual original physical top coefficient on an arbitrary cofinal native contact, with
arbitrary actual ambient frame open and literal calibrated raw Hom ratio on the exact same
affine localization. The old weighted symbol coefficient is read at the genuinely same field
contact. Neither the physical common G record nor any chosen canonical chart is specialized
here; the old exact ratio supplies hRawRatio. -/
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

theorem original_coble_actual_Ei_cofinal_top_and_same_residue_from_raw_calibrated_ratio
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
    (rad slope unit : (L K r.data.d)ˣ) (m : A K v t ⟶ B K v d)
    (c : ℕ→Γ(S₂ K v,r.r.chart.A.val))
    (hc : originalCobleActualEiWeightedLocalCoefficient K v i d (d/6) t m r.r -
      homogeneousWeightLift r.r.chart.radius r.r.chart.oldEquation t c ∈
        weightIdeal r.r.chart.radius r.r.chart.oldEquation (t+1))
    (hR : originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.radius =
      algebraMap (H K) (L K r.data.d) (Y K-Polynomial.C (Polynomial.C a))*↑rad)
    (hS : originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.oldEquation =
      algebraMap (H K) (L K r.data.d) (Z K-(Y K)^2)*↑slope)
    (hRawRatio : actualRefinementCoefficient r.r.chart.A.val r.data.f
      ((S₂ K v).presheaf.map (homOfLE hU).op (ambientNativeHomFrameCoefficient m U af bf)) =
      (↑unit : L K r.data.d)*algebraMap (H K) (L K r.data.d)
        (originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m)))
    (hRad : branchLocalPointEval K a r.data.d hD ↑rad=Rval)
    (hSlope : branchLocalPointEval K a r.data.d hD ↑slope=1)
    (hUnit : branchLocalPointEval K a r.data.d hD ↑unit=h⁻¹) :
    ∃ hP : (⊤ : (Spec (CommRingCat.of K)).Opens)≤p⁻¹ᵁ (f K v i ⁻¹ᵁ r.r.chart.A.val),
      ∀ k : Fin (t/2+1),
        (PowerSeries.coeff t (branchSeriesMap K a
            (originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m)))).coeff k.val =
          h*actualFieldPointOpenCoeff p (f K v i ⁻¹ᵁ r.r.chart.A.val) hP
            (originalCobleActualEiWeightedResidueRead K v i r.r.chart (c k.val))*Rval^(t-2*k.val) := by
  let φ := originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f
  have hLocal := original_coble_actual_weighted_local_Hom_coefficient_restrict_of_frames
    K v i d (d/6) t m r.r U hU af bf ha hb
  have hCoeff : φ (originalCobleActualEiWeightedLocalCoefficient K v i d (d/6) t m r.r) =
      (↑unit : L K r.data.d)*algebraMap (H K) (L K r.data.d)
        (originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m)) :=
    (congrArg φ hLocal).trans hRawRatio
  have hTop := original_coble_actual_Ei_individual_physical_top_scalar_coefficient K v i d t
    r.r P₀ a h Rval hh r.data.d hD r.data.f rad slope unit m c hc
    hR hS hCoeff hRad hSlope hUnit
  obtain ⟨hP,hRes⟩ := original_coble_actual_Ei_cofinal_contact_residue K v i d t P₀ T
    a z D r p hp hD
  refine ⟨hP,fun k => ?_⟩
  exact (hTop k).trans (congrArg (fun x : K => h*x*Rval^(t-2*k.val)) (hRes (c k.val)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
