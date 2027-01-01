import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueAliasesBase

/-! The Mark aliases, separately elaborated. No theorem or new premise. -/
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
abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
abbrev w := originalCobleDVRSecondGlobalWToSecond K (v K)
abbrev idx (b : Bool) (i : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
abbrev a (b : Bool) (i : Fin 10) := originalCobleEulerAllBranchParameter K (idx b i)
abbrev D (b : Bool) (i : Fin 10) := originalCobleActualEulerBranchDenominator K (idx b i)
abbrev pt (b : Bool) (i : Fin 10) := originalCobleGammaAOrderedContactToExceptional K (idx b i)
abbrev z₀ : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage16NativeContactReadback
