import EPIPaperISexticOriginalCobleWNamedNormalPulledPowerData

/-! The all-generator value, now independent of the later named normal degree comparison's local
graph geometry. Exact ePow and actual g/g^n are unchanged. -/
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

set_option maxRecDepth 1600 in
theorem original_actual_W_named_normal_pulled_tensor_power_generator_value
    (n : ℕ) (U : (Y K).affineOpens) (g : Γ(Y K,U.val)) (hg : IsRegular g)
    (hU : (J K).ideal U=Ideal.span {g}) :
    Scheme.Modules.Hom.app (X := W₀ K)
      (originalActualWNamedNormalPulledPowerTensorIso K n).hom ((j K)⁻¹ᵁ U.val)
      (nativeSiteTensorPowerPureSection (N K) ((j K)⁻¹ᵁ U.val)
        (actualNativePulledIdealGeneratorSection (j K) (J K) U g hg hU) n) =
      actualNativePulledIdealPowerGeneratorSection (j K) (J K) U g hg hU n :=
  (Classical.choose_spec (actual_native_pulled_ideal_tensor_power_on_all_generator_frames
    (j K) (J K) (original_actual_W_exceptional_regular_principal_atlas K) n)) U g hg hU

end EPIPaperISexticProj.E0AlgebraicSpecialization
