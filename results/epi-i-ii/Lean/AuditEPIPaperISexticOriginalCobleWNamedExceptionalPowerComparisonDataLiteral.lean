import EPIPaperISexticOriginalCobleWNamedExceptionalPowerComparisonData
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Literal
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualIdealRegularFrame
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev j := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev J := (j K).ker
private abbrev P (n : ℕ) := (pullback (j K)).obj ((J K)^n).sheaf
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev Qn (n : ℕ) := originalCobleWNamedBidegreeLine K (v K) (pz K) (2*(n:ℤ)) n

theorem literal_original_actual_W_named_exceptional_power_comparison (n : ℕ) :
    originalActualWNamedExceptionalPowerComparison K n =
      ((originalActualWNamedNormalPulledPowerTensorIso K n).symm ≪≫
        nativeSiteTensorPowerCongr (originalActualWNamedNormalPairComparison K) n ≪≫
        originalActualWNamedNormalTensorPowerFrameIso K n : P K n ≅ Qn K n) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization.Literal
