import EPIPaperISexticOriginalCobleDVRSecondActualWChosenTauNormalUnit
import EPIActualNativeNormalUnitPairRestriction
/-! Restrict the one chosen global actual τ-pairing from the
true original native row to the true smaller W-open. This retains
both same native row factors used in the physical seam comparison. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame
open EPI.ActualNativeRegularProductNormalLine EPI.ActualSiteTensorSection EPI.ActualPullbackOpenFrame
open EPI.ActualNativeNormalUnitPairRestriction EPI.ActualOpenDualFrame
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

theorem original_actual_W_chosen_tau_normal_unit_inverse_restricted_row
    (U : (F K v).affineOpens) (t tτ : actualReesIndex (I K v U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U)
    (T : (W K v).Opens) (hT : T≤(j K v)⁻¹ᵁ (originalCobleDVRSecondActualEveryNativeRowAffine K v U t).val) :
    let A := (originalCobleDVRSecondActualEveryNativeRowAffine K v U t).val
    let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K v U t tτ hτ
    let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K v U t tτ hτ
    let c := originalActualWOldIdealImageFrame K v A a
    let e := pullbackOpenFrame (j K v) A (J K v).sheaf b
    (originalActualWChosenTauNormalUnitInverse K v).hom.app T (1 : Γ(W K v,T)) =
      ambientCompatibleFrameSection (M K v) T
        (actualNativeOpenTensorPairFrame (S K v).sheaf (Q K v) T
          (restrictNativeFrame (S K v).sheaf (homOfLE hT) c)
          (restrictNativeFrame (Q K v) (homOfLE hT) e)) := by
  let A := (originalCobleDVRSecondActualEveryNativeRowAffine K v U t).val
  let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K v U t tτ hτ
  let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K v U t tτ hτ
  let c := originalActualWOldIdealImageFrame K v A a
  let e := pullbackOpenFrame (j K v) A (J K v).sheaf b
  exact actual_native_normal_unit_pair_restriction (S K v).sheaf (Q K v)
    (originalActualWChosenTauNormalUnitInverse K v) hT c e
    (original_actual_W_chosen_tau_normal_unit_inverse_row K v U t tτ hτ)

end EPIPaperISexticProj.E0AlgebraicSpecialization
