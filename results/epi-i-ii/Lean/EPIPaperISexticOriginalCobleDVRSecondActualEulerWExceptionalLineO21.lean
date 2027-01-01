import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamTensorUnit
import EPIPaperISexticOriginalCobleDVRSecondActualWComponentNormalLine
import EPIActualNativeLineTensorCancelIso

/-! Literal manuscript O_W(-W)=O(2,1) on the genuine chosen original
Euler W. The ambient exceptional ideal module is pulled back as a
module, not replaced by its zero image ideal in W. We cancel the
same actual Γ seam line from its two true inverse identities. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open OriginalWNativeHomGeometry
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularProductNormalLine
open EPI.ActualSiteTensorSection EPI.ActualNativeLineHomCancellation EPI.ActualOpenDualFrame
open EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev W₀ := W K (v K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev j := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev J := (j K).ker
private abbrev D := (originalCobleDVRSecondCentralGammaToW K (v K)).ker
private abbrev N := (pullback (j K)).obj (J K).sheaf
private abbrev L := originalActualEulerSeamPositiveLine K

private theorem named_line_frames : HasNativeCofinalFrames (L K) := by
  intro U x hx
  have hx' : x ∈ ⨆ p : Cell.{u}, C K (v K) (z K) p :=
    (lift_cover K (v K) (z K)).ge (Opens.mem_top x)
  obtain ⟨p,hp⟩ := Opens.mem_iSup.mp hx'
  let V := U⊓C K (v K) (z K) p
  let e := originalCobleWNamedBidegreeCellFrame K (v K) (z K) (2 : ℤ) 1 p.1.down p.2.down
  exact ⟨V,inf_le_left,⟨hx,hp⟩,⟨restrictNativeFrame (L K) (homOfLE inf_le_right) e⟩⟩

theorem original_coble_actual_Euler_W_exceptional_ideal_module_is_named_O21 :
    Nonempty (N K ≅ originalCobleWNamedBidegreeLine K (v K) (z K) (2 : ℤ) 1) := by
  have hJ : RegularPrincipalAroundEveryPoint (J K) :=
    (congrArg (fun I : (Y K).IdealSheafData => RegularPrincipalAroundEveryPoint I)
      (originalCobleDVRSecondGlobalW_same_kernel K (v K))).mpr
      (originalCobleDVRSecondGlobalExceptionalIdeal_regularPrincipal_everywhere K (v K))
  have hD : RegularPrincipalAroundEveryPoint (D K) :=
    original_coble_actual_W_seam_ideal_regular_principal_everywhere K (v K)
  have hNf : HasNativeCofinalFrames (N K) :=
    pullback_hasNativeCofinalFrames (j K) (J K).sheaf (ideal_hasNativeCofinalFrames (J K) hJ)
  have hDf : HasNativeCofinalFrames (D K).sheaf :=
    ideal_hasNativeCofinalFrames (D K) hD
  obtain ⟨eN⟩ := original_coble_actual_W_component_normal_line_tensor_Gamma_is_unit K (v K)
  let eL := originalActualEulerSeamTensorPositiveLineUnitIso K
  let e := TauCeti.SheafOfModules.tensorProductComm (W₀ K).sheaf (N K) (D K).sheaf ≪≫ eN
  let f := TauCeti.SheafOfModules.tensorProductComm (W₀ K).sheaf (L K) (D K).sheaf ≪≫ eL
  exact actual_native_siteTensor_common_line_cancel_iso (N K) (L K) (D K).sheaf
    hNf (named_line_frames K) hDf (e ≪≫ f.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
