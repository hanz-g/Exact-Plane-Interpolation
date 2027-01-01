import AuditEPIPaperISexticOriginalCobleWNamedExceptionalPowerComparisonDataLiteral

/-! Exact native local arrow equality of the chosen exceptional-power comparison and its
defining composite on the same original W. Independent of a particular physical row or its hEq. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W₀ := W K (v K)
private abbrev j := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev J := (j K).ker
private abbrev P (n : ℕ) := (pullback (j K)).obj ((J K)^n).sheaf
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev Qn (n : ℕ) := originalCobleWNamedBidegreeLine K (v K) (pz K) (2*(n:ℤ)) n

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_exceptional_power_comparison_app
    (n : ℕ) (T : (W₀ K).Opens) :
    Scheme.Modules.Hom.app (X := W₀ K) (originalActualWNamedExceptionalPowerComparison K n).hom T =
      Scheme.Modules.Hom.app (X := W₀ K)
        ((originalActualWNamedNormalPulledPowerTensorIso K n).symm ≪≫
          nativeSiteTensorPowerCongr (originalActualWNamedNormalPairComparison K) n ≪≫
          originalActualWNamedNormalTensorPowerFrameIso K n).hom T :=
  congrArg (fun e : P K n ≅ Qn K n =>
    Scheme.Modules.Hom.app (X := W₀ K) e.hom T)
    (Literal.literal_original_actual_W_named_exceptional_power_comparison K n)

end EPIPaperISexticProj.E0AlgebraicSpecialization
