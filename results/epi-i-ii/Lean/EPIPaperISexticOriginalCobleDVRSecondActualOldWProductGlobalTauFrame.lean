import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientProduct
import EPIPaperISexticOriginalCobleDVRSecondEveryOpenTauRegular
import EPIActualNativeGlobalRegularPrincipalIdealIso

/-! The product of the two original ambient component ideals has one
global native frame, the original coefficient parameter τ, with its
literal original structure-module inclusion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeGlobalRegularPrincipalIdealIso
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev X := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev W := (originalCobleDVRSecondGlobalWToSecond K v).ker
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_old_W_product_ideal_has_global_tau_frame :
    ∃ e : O (Y K v) ≅ ((X K v)*(W K v)).sheaf,
      e.hom ≫ ((X K v)*(W K v)).sheafι =
        (O (Y K v)).globalSectionsSmul (originalCobleDVRSecondGlobalParameter K v) := by
  apply exists_actual_native_regular_global_principal_ideal_iso
  · exact originalCobleDVRSecond_everyOpen_tau_regular K v
  · intro U
    exact (congrArg (fun I : (Y K v).IdealSheafData => I.ideal U)
      (original_coble_actual_old_and_W_ambient_ideal_product_is_tau K v)).trans
      (originalCobleDVRSecondCentral_affine_kernel_eq_span_parameter K v U)

end EPIPaperISexticProj.E0AlgebraicSpecialization
