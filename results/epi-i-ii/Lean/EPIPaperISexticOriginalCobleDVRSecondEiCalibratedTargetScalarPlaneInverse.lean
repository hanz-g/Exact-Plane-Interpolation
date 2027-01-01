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
theorem actual_stage9_plane_inverse_value (i : Fin 10) (d : ℕ) (I : Input K i d) :
    (E₁ K I).inv.app (W K I) (pulledT K I) = (1 : Γ(E K i,W K I)) := by
  have hPlane : (E₁ K I).hom.app (W K I) (1 : Γ(E K i,W K I))=pulledT K I :=
    original_coble_actual_Ei_varpi_physical_frame_value K i (q d) (n d) I.plane I.plane_over (V K I) (hP K I)
  exact (congrArg ((E₁ K I).inv.app (W K I)).hom hPlane.symm).trans
      (congrArg (fun m : O (E K i) ⟶ O (E K i) => m.app (W K I) (1 : Γ(E K i,W K I)))
        (E₁ K I).hom_inv_id)

end EPIPaperISexticProj.E0AlgebraicSpecialization
