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
theorem actual_stage9_structural_scalar_map (i : Fin 10) (d : ℕ) (I : Input K i d) :
    (l K i).app (V K I) (ellV K I*(aV K I)^(q d)) =
      ellE K I*(c K I)^(q d) := by
  have hell : (l K i).app (V K I) (ellV K I)=ellE K I :=
    original_Coble_actual_Ei_scalar_on_old_preimage K i (V K I) (hP K I) d
  exact (map_mul ((l K i).app (V K I)).hom (ellV K I) ((aV K I)^(q d))).trans
    (congrArg₂ (·*·) hell (map_pow ((l K i).app (V K I)).hom (aV K I) (q d)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
