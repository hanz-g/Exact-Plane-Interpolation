import EPIPaperISexticOriginalCobleDVRSecondActualOldWProductGlobalTauFrame
import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientPrincipalAtlas
import EPIPaperISexticOriginalCobleDVRSecondGlobalExceptionalRegularAtlas
import EPIPaperISexticOriginalCobleDVRSecondWIdealOnOld
import EPIActualNativePrincipalProductFrameCommute
import EPIActualNativeRegularIdealPullbackAtlases

/-! Separate each actual old normal-product input. The global
τ frame is commuted by the generic same-inclusion theorem, not
by elaborating an equality of enormous concrete ideal-module trees. -/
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
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_Coble_actual_old_normal_W_ideal_eq :
    I K v = (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker :=
  originalCobleDVRSecondGlobalW_same_kernel K v

theorem original_Coble_actual_old_normal_W_regular :
    RegularPrincipalAroundEveryPoint (I K v) := by
  rw [original_Coble_actual_old_normal_W_ideal_eq K v]
  exact originalCobleDVRSecondGlobalExceptionalIdeal_regularPrincipal_everywhere K v

theorem original_Coble_actual_old_normal_W_comap :
    (I K v).comap (j K v) = D K :=
  (congrArg (fun L : (Y K v).IdealSheafData => L.comap (j K v))
    (original_Coble_actual_old_normal_W_ideal_eq K v)).trans
      (originalCobleDVRSecondGlobalW_ambient_ideal_cuts_to_old_Gamma K v
        (originalCobleDVRSecondCentralOldInclusion K v)
        (originalCobleDVRSecondCentralOldInclusion_over_old K v))

theorem original_Coble_actual_old_normal_tau_product_frame :
    ∃ eT : O (Y K v) ≅ ((I K v)*(J K v)).sheaf,
      eT.hom ≫ ((I K v)*(J K v)).sheafι =
        (O (Y K v)).globalSectionsSmul (originalCobleDVRSecondGlobalParameter K v) :=
  EPI.ActualNativeRegularProductNormalLine.native_principal_product_frame_commute (I K v) (J K v)
    (originalCobleDVRSecondGlobalParameter K v)
    (original_coble_actual_old_W_product_ideal_has_global_tau_frame K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
