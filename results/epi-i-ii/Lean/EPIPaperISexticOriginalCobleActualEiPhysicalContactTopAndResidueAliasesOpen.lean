import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueAliasesBase

/-! The Open aliases, separately elaborated. No theorem or new premise. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage16NativeContactReadback
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeAmbientHomCoefficientOverlap EPI.ActualNativeLaurentChartReadback
open EPI.ActualAffineRefinementCoefficientNaturality EPI.ActualFieldPointRestrictScalar
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
abbrev hT₁ : (T K).val≤T₁ K :=
  (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K) (Q K).s).ge

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage16NativeContactReadback
