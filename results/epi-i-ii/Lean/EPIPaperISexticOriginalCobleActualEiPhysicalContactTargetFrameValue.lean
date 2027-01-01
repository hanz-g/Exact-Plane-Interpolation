import EPIPaperISexticOriginalCobleActualEiPhysicalContactTargetStage9Input
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeLaurentChartReadback EPI.ActualNativeDoubleProductImage
open EPI.ActualFieldPointRestrictScalar EPI.ActualAffinePolynomialCommonRefinement
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
open Stage18TargetNative
variable {i : Fin 10} {d t : ℕ} {b : Bool}

theorem actual_stage18_target_contact_frame_value (I : Input K i d t b) :
    s K I=ellE K I*(cR K I)^(q d) := by
  exact actual_stage9_target_scope_value K i d (actualStage18TargetStage9Input K I)

end EPIPaperISexticProj.E0AlgebraicSpecialization
