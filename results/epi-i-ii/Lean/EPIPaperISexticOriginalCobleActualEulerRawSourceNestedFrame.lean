import EPIPaperISexticOriginalCobleActualEulerRawPrincipalFrames
import EPIActualNativeRestrictedPulledFrameNested

/-! The literal chosen raw source on a true native principal row
restricts to the direct first-pullback frame on every smaller open.
All heavy E_i and cubic data are deliberately absent. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII EPIPaperI.CobleSecondBlowupChart
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev T₁ (A : D K) (r : actualReesIndex (I K A)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K A) r).val
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev M (t : ℕ) := ((originalCobleDVRFirstMarkedExceptionalIdeal K (v K))^t).sheaf
private abbrev N (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)

theorem original_coble_actual_native_raw_source_nested_frame
    (A : D K) (hu : IsRegular (u K A)) (r : actualReesIndex (I K A)) (t : ℕ)
    (R : (OriginalCobleDVRSecondGlobalRees K (v K)).Opens) (hR : R≤T₁ K A r) :
    nativeDirectSubopenFrame hR (N K t) (originalCobleActualSecondRawPhysicalSourceFrame K A hu r t) =
      restrictedPulledProductFrame (p K) (M K t) (U K A).val R
        (hR.trans (original_Coble_second_principal_chart_over_actual_first_affine K (v K) (U K A) r))
        (originalCobleActualGammaAFirstIdealPowerPhysicalFrame K A hu t) := by
  exact actual_native_restricted_pulled_Frame_nested (p K) (M K t) (U K A).val (T₁ K A r) R
    (original_Coble_second_principal_chart_over_actual_first_affine K (v K) (U K A) r) hR
    (originalCobleActualGammaAFirstIdealPowerPhysicalFrame K A hu t)
end EPIPaperISexticProj.E0AlgebraicSpecialization
