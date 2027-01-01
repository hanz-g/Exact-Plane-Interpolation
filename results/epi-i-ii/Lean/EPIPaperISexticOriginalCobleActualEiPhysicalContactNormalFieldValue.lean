import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalFrameValueLiteral
import EPIPaperISexticOriginalCobleActualEiPhysicalContactCubicFieldValuesLiteral
import EPIActualWeightedContactFactorValues

/-! Exact full original old-normal contact value theorem. The actual
local native frame and actual field calculations were checked independently;
join them on the same G,F and given cofinal chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeLaurentChartReadback EPI.ActualNativeDoubleProductImage
open EPI.ActualFieldPointRestrictScalar EPI.ActualAffinePolynomialCommonRefinement
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleSecondBlowupChart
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
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev l (i : Fin 10) := pullback.fst (p₀ K) (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev N := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev q (d : ℕ) := d/6
private abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
private abbrev idx (b : Bool) (i : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
private abbrev a (b : Bool) (i : Fin 10) := originalCobleEulerAllBranchParameter K (idx b i)
private abbrev D (b : Bool) (i : Fin 10) := originalCobleActualEulerBranchDenominator K (idx b i)
private abbrev pt (b : Bool) (i : Fin 10) := originalCobleGammaAOrderedContactToExceptional K (idx b i)
private abbrev H (b : Bool) (i : Fin 10) := paramPolynomial (RingHom.id K) (a K b i) (formA K)
private abbrev CValue {i : Fin 10} (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i) (b : Bool) :=
  F.κ*(originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i)).eval (a K b i)/(H K b i)^3

theorem original_coble_actual_Ei_physical_contact_normal_field_value
    (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i) (d t : ℕ)
    (P : OriginalCobleActualWPolynomialFrameChart K (v K) d t)
    (hCell : P.affine.inv≫P.U.ι=originalCobleDVRSecondActualEulerPolynomialCell K 1 0)
    (b : Bool) (r : originalCobleActualEulerPrescribedContactRefinement K d t P b i)
    (hOld : j K ⁻¹ᵁ r.r.chart.A.val≤originalCobleOldEiCubicContactNeighbourhood K i F.c)
    (hr : r.r.chart.radius=(S₂ K).presheaf.map (homOfLE r.leT).op G.radius)
    (hw : r.r.chart.oldEquation=(S₂ K).presheaf.map (homOfLE r.leT).op G.oldEquation)
    (hD : branchPointEval K (a K b i) r.data.d≠0)
    (hV : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ (f K i ⁻¹ᵁ r.r.chart.A.val)) :
    let R := r.r.chart.A.val
    let W := f K i ⁻¹ᵁ R
    let eN := originalCobleActualEiCalibratedWeightOneIso K (v K) i F.eNorm F.radiusIso
    let X : (E K i).Modules := (Scheme.Modules.pullback (f K i)).obj (N K).sheaf
    let Y : (E K i).Modules := (Scheme.Modules.pullback (f K i)).obj ((J₂ K)^2).sheaf
    let bN : SheafOfModules.unit W.toScheme.ringCatSheaf ≅ X.restrict W.ι := pullbackOpenFrame (f K i) R (N K).sheaf
      (generatorOpenIso (N K) r.r.chart.A r.r.chart.oldEquation
        r.r.chart.old_regular.left r.r.chart.old_ideal R le_rfl)
    let bY : SheafOfModules.unit W.toScheme.ringCatSheaf ≅ Y.restrict W.ι := pullbackOpenFrame (f K i) R ((J₂ K)^2).sheaf
      (originalCobleActualEiRadiusPowerFrame K (v K) i r.r.chart 2)
    let η := actualFieldPointOpenCoeff (pt K b i) W hV
    ∃ n : Γ(E K i,W),
      eN.hom.app W (ambientCompatibleFrameSection X W bN)=n • ambientCompatibleFrameSection Y W bY ∧
      η n=((H K b i)^6*(CValue K F b)^2)⁻¹ := by
  let R := r.r.chart.A.val
  let V := j K ⁻¹ᵁ R
  let W := f K i ⁻¹ᵁ R
  let hR := r.leT.trans (original_Coble_actual_GammaA_corrected_g_over_first_open K (A₀ K) (Q K))
  let hP := (original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K) R hR).trans
    (originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K))
  let aV : Γ(S K,V) := (j K).app R ((π K).appLE (U K).val R hR (α K))
  let cV := originalCobleOldPulledCubicCoefficient K F.c 0 V hP
  let η := actualFieldPointOpenCoeff (pt K b i) W hV
  let p : Γ(S K,V)→+*Γ(E K i,W) := ((l K i).app V).hom
  obtain ⟨bUnit,hUnit,hNorm⟩ :=
    literal_original_coble_actual_Ei_physical_normal_local_frame_value K G i F r.r.chart r.leT hOld hr hw
  obtain ⟨hα,hC⟩ :=
    literal_original_coble_actual_Ei_physical_contact_cubic_field_values K G i F d t P hCell b r hD hV
  have hVal := (exact_calibrated_weighted_contact_factor_values η p 0 aV cV bUnit 0
    (H K b i) (CValue K F b) 0 hUnit (map_zero η) hα hC).2
  exact ⟨p (↑bUnit⁻¹ : Γ(S K,V)),hNorm,hVal⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
