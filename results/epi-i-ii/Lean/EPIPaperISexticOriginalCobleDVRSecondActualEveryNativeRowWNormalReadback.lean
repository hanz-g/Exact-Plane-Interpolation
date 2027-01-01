import EPIPaperISexticOriginalCobleDVRSecondActualEveryNativeRowNormalFrames

/-! One actual global τ-normal product trivialization, compatible
with every genuine native row on the original W, including all
Euler-corrected rows. No extra pair-frame or image-frame equation
is hypothesized. This is the physical input for comparison with
the canonical graph seam frames, not a new named bidegree model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame
open EPI.ActualNativeRegularProductNormalLine EPI.ActualSiteTensorSection EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev j := originalCobleDVRSecondGlobalWToSecond K v
private abbrev J := (j K v).ker
private abbrev S := (originalCobleDVRSecondCentralGammaToW K v).ker
private abbrev Q := (pullback (j K v)).obj (J K v).sheaf
private abbrev M := siteTensor (S K v).sheaf (Q K v)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_actual_W_tau_normal_readback_on_every_native_row :
    ∃ e : O (W K v) ≅ M K v,
      ∀ (U : (F K v).affineOpens) (t tτ : actualReesIndex (I K v U))
        (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U),
        let A := (originalCobleDVRSecondActualEveryNativeRowAffine K v U t).val
        let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K v U t tτ hτ
        let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K v U t tτ hτ
        let V := (j K v)⁻¹ᵁ A
        let c := originalActualWOldIdealImageFrame K v A a
        e.hom.app V (1 : Γ(W K v,V)) =
          ambientCompatibleFrameSection (M K v) V
            (actualNativeOpenTensorPairFrame (S K v).sheaf (Q K v) V c
              (pullbackOpenFrame (j K v) A (J K v).sheaf b)) := by
  obtain ⟨e,he⟩ := original_coble_actual_W_component_tau_normal_frame_all_actual_values K v
  refine ⟨e,?_⟩
  intro U t tτ hτ
  let A := (originalCobleDVRSecondActualEveryNativeRowAffine K v U t).val
  let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K v U t tτ hτ
  let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K v U t tτ hτ
  let c := originalActualWOldIdealImageFrame K v A a
  exact he A a b c (original_actual_every_native_row_ambient_normal_product K v U t tτ hτ)
    (original_actual_W_old_ideal_image_frame_inclusion K v A a)

end EPIPaperISexticProj.E0AlgebraicSpecialization
