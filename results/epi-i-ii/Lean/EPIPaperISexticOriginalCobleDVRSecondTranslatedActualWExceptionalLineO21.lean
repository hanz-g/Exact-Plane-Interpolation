import EPIPaperISexticOriginalCobleDVRSecondTranslatedNamedLineTransport
import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamTensorUnit
import EPIActualNativeLineTensorCancelIso

/-! Actual translated normal inverse: pull back the genuine old
closed graph ideal tensor O(2,1) unit via the real scheme iso,
identify the included seam ideal, and use the generic original
τ-product theorem on the genuinely new W. Cancel the same actual
seam line, not an independently named line or reduced support. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open OriginalWNativeHomGeometry
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularProductNormalLine
open EPI.ActualSiteTensorSection EPI.ActualNativeLineHomCancellation EPI.ActualOpenDualFrame
open EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev v₀ := originalCobleDVRActualEulerCechArc K
private abbrev W₁ := W K (v K)
private abbrev W₀ := W K (v₀ K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
variable (A : D K) (Q : OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A)
variable (hm : OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement K A Q)
private abbrev z := originalCobleDVRActualTranslatedEulerProjection K A Q hm
private abbrev z₀ := originalCobleDVRSecondActualEulerProjection K
private abbrev F := (originalCobleDVRSecondTranslatedSeamIsoToOriginal K A Q hm).hom
private abbrev j := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev J := (j K).ker
private abbrev S := (originalCobleDVRSecondCentralGammaToW K (v K)).ker
private abbrev S₀ := (originalCobleDVRSecondCentralGammaToW K (v₀ K)).ker
private abbrev N := (pullback (j K)).obj (J K).sheaf
private abbrev L := originalCobleWNamedBidegreeLine K (v K) (z K A Q hm) 2 1
private abbrev L₀ := originalActualEulerSeamPositiveLine K
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem named_line_frames (v' : Fin 10 → K × K)
    (z' : W K v' ⟶ Proj (grade K)) :
    HasNativeCofinalFrames (originalCobleWNamedBidegreeLine K v' z' 2 1) := by
  intro U x hx
  have hx' : x∈⨆ p : Cell.{u}, C K v' z' p := (lift_cover K v' z').ge (Opens.mem_top x)
  obtain ⟨p,hp⟩ := Opens.mem_iSup.mp hx'
  let V := U⊓C K v' z' p
  let e := originalCobleWNamedBidegreeCellFrame K v' z' (2 : ℤ) 1 p.1.down p.2.down
  exact ⟨V,inf_le_left,⟨hx,hp⟩,⟨restrictNativeFrame (originalCobleWNamedBidegreeLine K v' z' 2 1)
    (homOfLE inf_le_right) e⟩⟩

theorem original_Coble_translated_actual_seam_tensor_O21_unit :
    Nonempty (siteTensor (S K).sheaf (L K A Q hm) ≅ O (W₁ K)) := by
  let F₁ := F K A Q hm
  have hS₀ : RegularPrincipalAroundEveryPoint (S₀ K) :=
    original_coble_actual_W_seam_ideal_regular_principal_everywhere K (v₀ K)
  obtain ⟨eD,_⟩ := originalCobleDVRSecondTranslatedSeamIsoToOriginal_ideal_module K A Q hm
  obtain ⟨eL⟩ := original_Coble_translated_actual_named_line_pullback K A Q hm 2 1
  obtain ⟨eT⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames F₁ (S₀ K).sheaf (L₀ K)
    (ideal_hasNativeCofinalFrames (S₀ K) hS₀) (named_line_frames K (v₀ K) (z₀ K))
  let e₀ := TauCeti.SheafOfModules.tensorProductCongrLeft (W₁ K).sheaf
    (N := (pullback F₁).obj (L₀ K)) eD
  let e₁ := TauCeti.SheafOfModules.tensorProductCongrRight (W₁ K).sheaf
    (M := (S K).sheaf) eL
  let e := originalActualEulerSeamTensorPositiveLineUnitIso K
  exact ⟨(eT ≪≫ e₀ ≪≫ e₁).symm ≪≫ (pullback F₁).mapIso e ≪≫
    EPI.ActualPullbackOpenFrame.pullbackUnitIso F₁⟩

theorem original_Coble_translated_actual_W_exceptional_ideal_module_is_named_O21 :
    Nonempty (N K ≅ L K A Q hm) := by
  have hJ : RegularPrincipalAroundEveryPoint (J K) :=
    (congrArg (fun I : (Y K).IdealSheafData => RegularPrincipalAroundEveryPoint I)
      (originalCobleDVRSecondGlobalW_same_kernel K (v K))).mpr
      (originalCobleDVRSecondGlobalExceptionalIdeal_regularPrincipal_everywhere K (v K))
  have hS : RegularPrincipalAroundEveryPoint (S K) :=
    original_coble_actual_W_seam_ideal_regular_principal_everywhere K (v K)
  have hNf : HasNativeCofinalFrames (N K) :=
    pullback_hasNativeCofinalFrames (j K) (J K).sheaf (ideal_hasNativeCofinalFrames (J K) hJ)
  have hSf : HasNativeCofinalFrames (S K).sheaf :=
    ideal_hasNativeCofinalFrames (S K) hS
  obtain ⟨eN⟩ := original_coble_actual_W_component_normal_line_tensor_Gamma_is_unit K (v K)
  obtain ⟨eL⟩ := original_Coble_translated_actual_seam_tensor_O21_unit K A Q hm
  let e := TauCeti.SheafOfModules.tensorProductComm (W₁ K).sheaf (N K) (S K).sheaf ≪≫ eN
  let f := TauCeti.SheafOfModules.tensorProductComm (W₁ K).sheaf (L K A Q hm) (S K).sheaf ≪≫ eL
  exact actual_native_siteTensor_common_line_cancel_iso (N K) (L K A Q hm) (S K).sheaf
    hNf (named_line_frames K (v K) (z K A Q hm)) hSf (e ≪≫ f.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
