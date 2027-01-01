import EPIPaperISexticOriginalCobleDVRSecondEiCalibratedTargetScalarData

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open EPI.ActualNativePulledFrameUnit EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeDoubleProductImage
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
open Stage9Native
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
theorem actual_stage9_iterated_input_value (i : Fin 10) (d : ℕ) (I : Input K i d) :
    (((pullbackComp (l K i) (j K)).inv.app (B K d)).app (W K I) (inputSection K I)) =
      pulledS K I :=
  actual_native_pullback_open_frame_iterated_value (j K) (l K i) (B K d) (R K I) I.frame

theorem actual_stage9_residue_value (i : Fin 10) (d : ℕ) (I : Input K i d) :
    c K I = residueC K I :=
  (I.chart.residue_on_coeff (aR K I)).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
