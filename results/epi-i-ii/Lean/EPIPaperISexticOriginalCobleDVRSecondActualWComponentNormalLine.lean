import EPIPaperISexticOriginalCobleDVRSecondActualWSeamRegularAtlas
import EPIPaperISexticOriginalCobleDVRSecondActualOldWProductGlobalTauFrame
import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientPrincipalAtlas
import EPIPaperISexticOriginalCobleDVRSecondGlobalExceptionalRegularAtlas
import EPIActualNativeRegularProductNormalLine

/-! True W normal module is inverse to its actual closed Γ seam ideal.
The actual product of the two ambient regular Cartier ideals has
the principal τ frame. Keep the ambient W ideal *module* after
pullback, rather than its vanishing image ideal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularProductNormalLine
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev j := originalCobleDVRSecondGlobalWToSecond K v
private abbrev I := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev J := (j K v).ker
private abbrev D := (originalCobleDVRSecondCentralGammaToW K v).ker
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_W_component_normal_line_tensor_Gamma_is_unit :
    Nonempty (TauCeti.SheafOfModules.tensorProduct (W K v).sheaf (D K v).sheaf
      ((pullback (j K v)).obj (J K v).sheaf) ≅ O (W K v)) := by
  have hI : RegularPrincipalAroundEveryPoint (I K v) :=
    original_coble_actual_old_ambient_ideal_regular_principal_everywhere K v
  have hJ : RegularPrincipalAroundEveryPoint (J K v) :=
    (congrArg (fun L : (Y K v).IdealSheafData => RegularPrincipalAroundEveryPoint L)
      (originalCobleDVRSecondGlobalW_same_kernel K v)).mpr
        (originalCobleDVRSecondGlobalExceptionalIdeal_regularPrincipal_everywhere K v)
  have hD : (I K v).comap (j K v)=D K v := original_coble_actual_old_ambient_ideal_on_global_W K v
  have hR : RegularPrincipalAroundEveryPoint (D K v) :=
    original_coble_actual_W_seam_ideal_regular_principal_everywhere K v
  obtain ⟨eT,_⟩ := original_coble_actual_old_W_product_ideal_has_global_tau_frame K v
  exact exists_actual_native_regular_product_normal_named_tensor (j K v) (I K v) (J K v) (D K v)
    hD hI hJ hR eT
end EPIPaperISexticProj.E0AlgebraicSpecialization
