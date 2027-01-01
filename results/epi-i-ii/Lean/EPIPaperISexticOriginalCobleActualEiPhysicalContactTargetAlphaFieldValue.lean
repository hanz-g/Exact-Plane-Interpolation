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

theorem actual_stage18_target_contact_alpha_field_value (I : Input K i d t b) :
    η K I (p K I (aV K I))=(H K b i)^6 :=
  (original_coble_actual_Ei_physical_contact_cubic_field_values K I.G i I.F d t
    (P₀ K d t) (original_Coble_W_canonical_actual_framed_polynomial_cell_arrow K d t pCell)
    b I.contact I.denominator_ne I.point_le).1

end EPIPaperISexticProj.E0AlgebraicSpecialization
