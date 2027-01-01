import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueAliasesBase

/-! The Frames aliases, separately elaborated. No theorem or new premise. -/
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
abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
abbrev BS (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage16NativeContactReadback
