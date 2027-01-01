import EPIPaperISexticOriginalCobleDVRSecondActualWComponentNormalLine
import EPIActualNativeNormalProductProperty

/-! All actual compatible normal-product frame values on the genuine
original W, using the actual ambient τ product. This is the W-side
specialization of the native all-frame property, not the old-side
specialization and not an assumed numerical line degree. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularProductNormalLine
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev j := originalCobleDVRSecondGlobalWToSecond K v
private abbrev I := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev J := (j K v).ker
private abbrev D := (originalCobleDVRSecondCentralGammaToW K v).ker

theorem original_coble_actual_W_component_tau_normal_frame_all_actual_values :
    NativeNormalProductAllFrameProperty (j K v) (I K v) (J K v) (D K v)
      (originalCobleDVRSecondGlobalParameter K v) := by
  have hJ : RegularPrincipalAroundEveryPoint (J K v) :=
    (congrArg (fun L : (Y K v).IdealSheafData => RegularPrincipalAroundEveryPoint L)
      (originalCobleDVRSecondGlobalW_same_kernel K v)).mpr
      (originalCobleDVRSecondGlobalExceptionalIdeal_regularPrincipal_everywhere K v)
  exact native_normal_product_property (j K v) (I K v) (J K v) (D K v)
    (original_coble_actual_old_ambient_ideal_on_global_W K v)
    (original_coble_actual_old_ambient_ideal_regular_principal_everywhere K v)
    hJ
    (original_coble_actual_W_seam_ideal_regular_principal_everywhere K v)
    (originalCobleDVRSecondGlobalParameter K v)
    (original_coble_actual_old_W_product_ideal_has_global_tau_frame K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
