import EPIPaperISexticOriginalCobleDVRSecondActualOldNormalInputs
import EPIActualNativeNormalProductProperty

/-! The original old normal product all-frame endpoint, with the
same preimage ideals, same section and exact all-frame proposition
already established generically. -/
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
private abbrev S := OriginalCobleGluedOldArm K
private abbrev j : S K ⟶ Y K v :=
  originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v
private abbrev I := (originalCobleDVRSecondGlobalWToSecond K v).ker
private abbrev J := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev D := originalCobleStrictTransformIdeal K

theorem original_coble_actual_old_component_tau_normal_frame_all_actual_values :
    NativeNormalProductAllFrameProperty (j K v) (I K v) (J K v) (D K)
      (originalCobleDVRSecondGlobalParameter K v) :=
  native_normal_product_property (j K v) (I K v) (J K v) (D K)
    (original_Coble_actual_old_normal_W_comap K v)
    (original_Coble_actual_old_normal_W_regular K v)
    (original_coble_actual_old_ambient_ideal_regular_principal_everywhere K v)
    (originalCobleOldStrictTransform_regular_principal_everywhere K)
    (originalCobleDVRSecondGlobalParameter K v)
    (original_Coble_actual_old_normal_tau_product_frame K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
