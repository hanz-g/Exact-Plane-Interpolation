import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalar
import EPIPaperISexticOriginalCobleDVRSecondPhysicalRawTargetFrame
import EPIActualNativeComparedPullbackFrameIteratedSection
import EPIPaperISexticOriginalCobleDVRSecondWReplacedNativeTargetTransition

/-! Exact raw native W ambient section as the iterated pullback
of the same first product generator. Independent of the old→binary
signed generator comparison. The original raw frame definition
is retained under its original public name. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualNativePullbackSections
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeRegularProductPullback
open EPI.ActualSignedProjPulledFrames EPI.ActualNativeFrameCoefficient
open EPIPaperI.CobleSecondBlowupChart BiranII
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D₀ := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D₀ K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev i := originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev M (d q : ℕ) := originalCobleDVRFirstMarkedPlaneTwist K (v K) d (2*q)
private abbrev P (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K (v K) d q
private abbrev S (d q : ℕ) := (pullback (w K)).obj ((pullback (i K)).obj (P K d q))
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev I (A : D₀ K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev T₁ (A : D₀ K) (r : actualReesIndex (I K A)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K A) r).val

abbrev originalCobleActualWRawPhysicalAmbientFrame
    (A : D₀ K) (r : actualReesIndex (I K A)) (d q : ℕ)
    (T : (W K).Opens) (hT : T ≤ f K ⁻¹ᵁ T₁ K A r) :=
  restrictNativeFrame (S K d q) (homOfLE hT)
    (originalCobleDVRSecondW_ambient_raw_frame K (v K) d q (T₁ K A r)
      (original_Coble_native_second_raw_ambient_frame K (v K) (U K A) r d q
        (originalCobleActualGammaAFirstPhysicalProductFrame K A d (2*q))))

theorem original_Coble_actual_W_raw_ambient_frame_iterated_first_generator
    (A : D₀ K) (r : actualReesIndex (I K A)) (d q : ℕ)
    (T : (W K).Opens) (hT : T ≤ f K ⁻¹ᵁ T₁ K A r)
    (hu₃ : T ≤ w K ⁻¹ᵁ (i K ⁻¹ᵁ T₁ K A r)) :
    let U₁ := T₁ K A r
    let U₂ := i K ⁻¹ᵁ U₁
    let hu₁ := original_Coble_second_principal_chart_over_actual_first_affine K (v K) (U K A) r
    ambientCompatibleFrameSection (S K d q) T
      (originalCobleActualWRawPhysicalAmbientFrame K A r d q T hT) =
      actualNativePullSectionLE (w K) ((pullback (i K)).obj (P K d q)) U₂ T hu₃
        (actualNativePullSectionLE (i K) (P K d q) U₁ U₂ le_rfl
          (actualNativePullSectionLE (p K) (M K d q) (U K A).val U₁ hu₁
            (originalCobleActualGammaAFirstProductGeneratorSection K A d q))) := by
  let U₁ := T₁ K A r
  let U₂ := i K ⁻¹ᵁ U₁
  let hu₁ := original_Coble_second_principal_chart_over_actual_first_affine K (v K) (U K A) r
  let F := originalCobleActualGammaAFirstPhysicalProductFrame K A d (2*q)
  let E₁ := original_Coble_native_second_raw_ambient_frame K (v K) (U K A) r d q F
  let h := originalCobleDVRSecondGlobalWToCentral_over_ambient K (v K)
  have hR := actual_compared_pullback_frame_section_iterated (i K) (w K) (f K) h
    (P K d q) U₁ U₂ T le_rfl hu₃ hT E₁
  have h₁ := actual_native_restricted_pulled_frame_value (p K) (M K d q) (U K A).val U₁ hu₁ F
  exact hR.trans (congrArg (fun z => actualNativePullSectionLE (w K)
      ((pullback (i K)).obj (P K d q)) U₂ T hu₃
      (actualNativePullSectionLE (i K) (P K d q) U₁ U₂ le_rfl z)) h₁)

end EPIPaperISexticProj.E0AlgebraicSpecialization
