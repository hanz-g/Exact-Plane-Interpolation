import EPIPaperISexticOriginalCobleActualEiPhysicalContactTargetFieldData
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

theorem actual_stage18_target_contact_residue_on_coeff (I : Input K i d t b) :
    cR K I=p K I (aV K I) :=
  I.contact.r.chart.residue_on_coeff (aR K I)

theorem actual_stage18_target_contact_ell_field_value (I : Input K i d t b) :
    η K I (ellE K I)=ell K d :=
  original_Coble_actual_Ei_structural_scalar_at_ordered_contact K i b (W K I) d I.point_le

end EPIPaperISexticProj.E0AlgebraicSpecialization
