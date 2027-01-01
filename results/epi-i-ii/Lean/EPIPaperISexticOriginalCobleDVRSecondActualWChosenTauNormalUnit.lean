import EPIPaperISexticOriginalCobleDVRSecondActualEveryNativeRowWNormalReadback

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

/-! Keep one actual global τ trivialization once and for all.
The same choice reads the physical tensor pair on every actual row. -/
def originalActualWChosenTauNormalUnitInverse : O (W K v) ≅ M K v :=
  Classical.choose (original_actual_W_tau_normal_readback_on_every_native_row K v)

theorem original_actual_W_chosen_tau_normal_unit_inverse_row
    (U : (F K v).affineOpens) (t tτ : actualReesIndex (I K v U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U) :
    let A := (originalCobleDVRSecondActualEveryNativeRowAffine K v U t).val
    let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K v U t tτ hτ
    let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K v U t tτ hτ
    let V := (j K v)⁻¹ᵁ A
    let c := originalActualWOldIdealImageFrame K v A a
    (originalActualWChosenTauNormalUnitInverse K v).hom.app V (1 : Γ(W K v,V)) =
      ambientCompatibleFrameSection (M K v) V
        (actualNativeOpenTensorPairFrame (S K v).sheaf (Q K v) V c
          (pullbackOpenFrame (j K v) A (J K v).sheaf b)) :=
  (Classical.choose_spec (original_actual_W_tau_normal_readback_on_every_native_row K v)) U t tτ hτ

end EPIPaperISexticProj.E0AlgebraicSpecialization
