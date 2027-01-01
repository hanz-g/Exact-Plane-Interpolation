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
theorem actual_stage9_old_calibrated_value (i : Fin 10) (d : ℕ) (I : Input K i d) :
    (E₀ K I).hom.app (V K I) (oldS K I) =
      (ellV K I*(aV K I)^(q d)) • oldT K I :=
  original_coble_actual_GammaA_cofinal_old_target_scalar_value K d I.insertion I.sextic I.sextic_include
    (R K I) I.hT I.hR I.frame I.frame_raw

end EPIPaperISexticProj.E0AlgebraicSpecialization
