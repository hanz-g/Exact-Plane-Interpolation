import EPIPaperISexticOriginalCobleWNamedNormalPulledPowerData
import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerFrameData
import EPIPaperISexticOriginalCobleWNamedNormalPairComparison
import EPIActualNativeTensorPowerPureScalar

/-! Same actual original W and the exact one chosen all-generator pulled ideal-power comparison,
now proved independently. Define only the original actual comparison into literal O(2n,n); the
same first-normal and named-power isomorphisms are unchanged. No duplicate choice or generic
power-generator theorem. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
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

set_option maxRecDepth 1600 in
def originalActualWNamedExceptionalPowerComparison (n : ℕ) :
    P K n ≅ Qn K n :=
  (originalActualWNamedNormalPulledPowerTensorIso K n).symm ≪≫
    nativeSiteTensorPowerCongr (originalActualWNamedNormalPairComparison K) n ≪≫
    originalActualWNamedNormalTensorPowerFrameIso K n

end EPIPaperISexticProj.E0AlgebraicSpecialization
