import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueAliasesOpen
import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueAliasesFrames
import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueAliasesChart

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

theorem stage16CanonicalPBaseOpenLe (d t : ℕ) :
    (P₀ K d t).U≤(originalCobleDVRSecondActualEulerBaseProjection K)⁻¹ᵁ
      Proj.basicOpen (grade K) (coordZ K) :=
  inf_le_left

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage16NativeContactReadback
