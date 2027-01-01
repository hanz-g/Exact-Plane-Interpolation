import EPIPaperISexticOriginalCobleDVRActualGammaAWholeEulerCochain
import EPIPaperISexticOriginalCobleDVRSecondGlobalExceptionalRegularAtlas
import EPIPaperISexticOriginalCobleDVRSecondGlobalExceptionalOverGamma
import EPIActualNativePulledIdealTensorPowerAllFrames

/-! Actual chosen original W, same j and j.ker as the named normal comparison. Split only the
chosen pulled ideal-power DATA from the later named degree comparison. No seam normalization or
new geometry is needed to choose this very same power iso. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualIdealRegularFrame
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev j := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev J := (j K).ker
private abbrev N := (pullback (j K)).obj (J K).sheaf
private abbrev P (n : ℕ) := (pullback (j K)).obj ((J K)^n).sheaf

theorem original_actual_W_exceptional_regular_principal_atlas :
    RegularPrincipalAroundEveryPoint (J K) :=
  (congrArg (fun I : (Y K).IdealSheafData => RegularPrincipalAroundEveryPoint I)
    (originalCobleDVRSecondGlobalW_same_kernel K (v K))).mpr
    (originalCobleDVRSecondGlobalExceptionalIdeal_regularPrincipal_everywhere K (v K))

def originalActualWNamedNormalPulledPowerTensorIso (n : ℕ) :
    nativeSiteTensorPower (W₀ K) (N K) n ≅ P K n :=
  Classical.choose (actual_native_pulled_ideal_tensor_power_on_all_generator_frames
    (j K) (J K) (original_actual_W_exceptional_regular_principal_atlas K) n)

end EPIPaperISexticProj.E0AlgebraicSpecialization
