import EPIPaperISexticOriginalCobleDVRSecondActualOldWProductGlobalTauFrame
import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientPrincipalAtlas
import EPIPaperISexticOriginalCobleDVRSecondGlobalExceptionalRegularAtlas
import EPIPaperISexticOriginalCobleDVRSecondWIdealOnOld
import EPIActualNativeRegularProductNormalLine

/-! The actual normal-line identification on the original old component.
The image ideal of the old component itself is not used: it would
vanish after restriction. The actual pulled *ideal module* is kept.
Together with the actual Γ ideal module it has a trivial site tensor. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularProductNormalLine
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

theorem original_coble_actual_old_component_normal_line_tensor_Gamma_is_unit :
    Nonempty (TauCeti.SheafOfModules.tensorProduct (S K).sheaf (D K).sheaf
      ((pullback (j K v)).obj (J K v).sheaf) ≅ O (S K)) := by
  have hW : I K v = (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker :=
    originalCobleDVRSecondGlobalW_same_kernel K v
  have hI : RegularPrincipalAroundEveryPoint (I K v) := by
    rw [hW]
    exact originalCobleDVRSecondGlobalExceptionalIdeal_regularPrincipal_everywhere K v
  have hJ : RegularPrincipalAroundEveryPoint (J K v) :=
    original_coble_actual_old_ambient_ideal_regular_principal_everywhere K v
  have hR : RegularPrincipalAroundEveryPoint (D K) :=
    originalCobleOldStrictTransform_regular_principal_everywhere K
  have hD : (I K v).comap (j K v) = D K :=
    (congrArg (fun L : (Y K v).IdealSheafData => L.comap (j K v)) hW).trans
      (originalCobleDVRSecondGlobalW_ambient_ideal_cuts_to_old_Gamma K v
        (originalCobleDVRSecondCentralOldInclusion K v)
        (originalCobleDVRSecondCentralOldInclusion_over_old K v))
  obtain ⟨eT,_⟩ := original_coble_actual_old_W_product_ideal_has_global_tau_frame K v
  let e : O (Y K v) ≅ ((I K v)*(J K v)).sheaf :=
    eT ≪≫ eqToIso (congrArg (fun L : (Y K v).IdealSheafData => L.sheaf)
      (mul_comm (J K v) (I K v)))
  exact exists_actual_native_regular_product_normal_named_tensor (j K v) (I K v) (J K v) (D K)
    hD hI hJ hR e

end EPIPaperISexticProj.E0AlgebraicSpecialization
