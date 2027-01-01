import EPIPaperISexticOriginalCobleActualEiIntrinsicContactFramesToField
import EPIPaperISexticOriginalCobleActualEiRawSourceRadiusOfActualTrace

/-! Same actual local physical coefficient, now consuming the checked
    source-radius trace directly with variable A and q. No fixed-G
    source specialization, no extra chart-family or hTop premise. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualNativeRegularIdealPullback EPI.ActualSiteTensorSection
open EPI.ActualOpenDualFrame EPI.ActualFieldPointRestrictScalar
open EPI.ActualAffineRefinementCoefficientNaturality
open Stage18PairNative
open BiranII EPIPaperI.CobleSecondBlowupChart
open EPI.ActualNativeLaurentChartReadback EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev pt (b : Bool) (i : Fin 10) :=
  originalCobleGammaAOrderedContactToExceptional K (b,originalCobleFinTenOrder i)
private abbrev a (b : Bool) (i : Fin 10) :=
  originalCobleEulerAllBranchParameter K (b,originalCobleFinTenOrder i)
private abbrev H (b : Bool) (i : Fin 10) := paramPolynomial (RingHom.id K) (a K b i) (formA K)
private abbrev CValue {i : Fin 10} (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i) (b : Bool) :=
  F.κ*(originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i)).eval (a K b i)/(H K b i)^3
private abbrev ell (d : ℕ) := originalCobleActualPlaneCutXzeroScalar K d
private abbrev rho (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (k : Fin (t/2+1)) (r : FC K i d t) : Γ(E K i,V K i d t r) :=
  actualOriginalEiIntrinsicChartResidue K i d t m Dg k r
private abbrev s (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m) (r : FC K i d t) : Γ(E K i,V K i d t r) :=
  actualOriginalEiIntrinsicChartTarget K i d t Dg.extending r
private abbrev η (i : Fin 10) (d t : ℕ) (b : Bool) (r : FC K i d t)
    (hV : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ V K i d t r) :
    Γ(E K i,V K i d t r)→+*K :=
  actualFieldPointOpenCoeff (pt K b i) (V K i d t r) hV
private abbrev RawFirstData := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev RawFirstOpen (A : RawFirstData K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev RawCenter (A : RawFirstData K) :=
  (originalCobleDVRSecondCenter K (v K)).ideal (RawFirstOpen K A)
private abbrev RawPrincipal (A : RawFirstData K) (q : actualReesIndex (RawCenter K A)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (RawFirstOpen K A) q).val
private abbrev RawRadius (A : RawFirstData K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev RawProjection := originalCobleDVRSecondGlobalProjection K (v K)

theorem actual_original_Ei_intrinsic_single_contact_field_calibration_from_native_source_trace
    (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
    (k : Fin (t/2+1)) (b : Bool) (r : FC K i d t)
    (hV : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ V K i d t r)
    (n : Γ(E K i,V K i d t r))
    (A : RawFirstData K) (hu : IsRegular (RawRadius K A))
    (q : actualReesIndex (RawCenter K A))
    (hS : r.chart.A.val≤RawPrincipal K A q)
    (hR : r.chart.A.val≤(RawProjection K)⁻¹ᵁ (RawFirstOpen K A).val)
    (hr : r.chart.radius=(RawProjection K).appLE (RawFirstOpen K A).val r.chart.A.val hR
      (RawRadius K A))
    (ha : r.sourceFrame=nativeDirectSubopenFrame hS (AS K t)
      (originalCobleActualSecondRawPhysicalSourceFrame K A hu q t))
    (hN : ActualOriginalEiIntrinsicNormalChartCondition K i d t F r n)
    (hs : η K i d t b r hV (s K i d t m Dg r)=ell K d*((H K b i)^6)^(d/6))
    (hn : η K i d t b r hV n=((H K b i)^6*(CValue K F b)^2)⁻¹) :
    (originalOldFibreSpecCoefficient (pt K false i)).hom
      (actual_original_Ei_intrinsic_global_physical_symbol_scalar K i d t m Dg F k).val =
      ell K d*((H K b i)^6)^(d/6)*(((H K b i)^6*(CValue K F b)^2)⁻¹)^k.val*
        η K i d t b r hV (rho K i d t m Dg k r) := by
  have hA := original_coble_actual_Ei_raw_source_closed_radius_value_of_actual_trace
    K A hu q i t r.chart hS hR hr r.sourceFrame ha
    Dg.extending.sourceIso Dg.extending.source_inclusion
  exact actual_original_Ei_intrinsic_single_contact_field_calibration_from_native_frames
    K i d t m Dg F k b r hV n hA hN hs hn
end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
