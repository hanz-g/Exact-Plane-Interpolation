import EPIPaperISexticOriginalCobleActualEiPhysicalContactTargetFrameValue
import EPIPaperISexticOriginalCobleActualEiPhysicalContactTargetResidueAndEll
import EPIPaperISexticOriginalCobleActualEiPhysicalContactTargetAlphaFieldValue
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

theorem actual_stage18_target_contact_field_join (I : Input K i d t b) :
    targetAssertion K I := by
  have hTarget := actual_stage18_target_contact_frame_value K I
  have hResid := actual_stage18_target_contact_residue_on_coeff K I
  have hAlpha := actual_stage18_target_contact_alpha_field_value K I
  have hEll := actual_stage18_target_contact_ell_field_value K I
  change η K I (s K I)=ell K d*((H K b i)^6)^(q d)
  calc
    _ = η K I (ellE K I*(cR K I)^(q d)) := congrArg (η K I) hTarget
    _ = η K I (ellE K I)*(η K I (p K I (aV K I)))^(q d) := by
      rw [hResid,map_mul,map_pow]
    _ = _ := congrArg₂ (fun x y : K => x*y^(q d)) hEll hAlpha

end EPIPaperISexticProj.E0AlgebraicSpecialization
