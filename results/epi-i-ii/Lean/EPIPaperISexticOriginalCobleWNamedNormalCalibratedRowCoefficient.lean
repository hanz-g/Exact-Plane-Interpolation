import EPIPaperISexticOriginalCobleWNamedNormalPairComparison
import EPIPaperISexticOriginalCobleWChosenTauNormalRestrictedRow
import EPIPaperISexticOriginalCobleWSeamEveryNativeRowCalibratedFrame

/-! The chosen global normal-line comparison sends the literal
physical native exceptional frame to the canonical named O(2,1)
frame on the genuine common affine, exactly with coefficient one
when the actual included old τ/row equals the actual graph generator.
This is a frame calibration, not merely a line bundle isomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualPullbackOpenFrame EPI.ActualNativeAmbientHomCoefficientOverlap
open EPI.ActualSiteTensorSection EPI.ActualNativeNormalPairInverseCancellation
open OriginalWNativeHomGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev I (U : (F K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal U
private abbrev j := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev D := (originalCobleDVRSecondCentralGammaToW K (v K)).ker
private abbrev V := originalCobleDVRSecondActualEveryNativeRowAffine K (v K)
private abbrev z := originalCobleDVRSecondActualEveryNativeRowOldGenerator K (v K)
private abbrev C (i k : Fin 2) := originalActualEulerSeamCellOpen K i k
private abbrev J := (j K).ker
private abbrev N := (pullback (j K)).obj (J K).sheaf
private abbrev L := originalActualEulerSeamPositiveLine K
private abbrev pz := originalCobleDVRSecondActualEulerProjection K

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_normal_calibrated_row_coefficient
    (i k : Fin 2) (U : (F K).affineOpens) (t tτ : actualReesIndex (I K U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K (v K) U)
    (T : (W K).affineOpens) (h₀ : T.val≤C K i k)
    (h₁ : T.val≤(j K)⁻¹ᵁ (V K U t).val)
    (hEq : (W K).presheaf.map (homOfLE h₁).op ((j K).app (V K U t).val (z K U t tτ)) =
      (W K).presheaf.map (homOfLE h₀).op (originalActualEulerSeamCanonicalGenerator K i k)) :
    let A := (V K U t).val
    let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K (v K) U t tτ hτ
    let a := restrictNativeFrame (N K) (homOfLE h₁) (pullbackOpenFrame (j K) A (J K).sheaf b)
    let ell := restrictNativeFrame (L K) (homOfLE h₀)
      (originalCobleWNamedBidegreeCellFrame K (v K) (pz K) (2:ℤ) 1 i k)
    ambientNativeHomFrameCoefficient (originalActualWNamedNormalPairComparison K).hom T.val a ell=1 := by
  let A := (V K U t).val
  let a₀ := originalCobleDVRSecondActualEveryNativeRowOldFrame K (v K) U t tτ hτ
  let b₀ := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K (v K) U t tτ hτ
  let c' := restrictNativeFrame (D K).sheaf (homOfLE h₁) (originalActualWOldIdealImageFrame K (v K) A a₀)
  let c := restrictNativeFrame (D K).sheaf (homOfLE h₀) (originalActualEulerSeamCanonicalIdealFrame K i k)
  let a := restrictNativeFrame (N K) (homOfLE h₁) (pullbackOpenFrame (j K) A (J K).sheaf b₀)
  let b := restrictNativeFrame (L K) (homOfLE h₀)
    (originalCobleWNamedBidegreeCellFrame K (v K) (pz K) (2:ℤ) 1 i k)
  let p : Cell.{u} := (ULift.up i,ULift.up k)
  have hD : ambientCompatibleFrameSection (D K).sheaf T.val c' =
      (↑(1 : (Γ(W K,T.val))ˣ) : Γ(W K,T.val)) • ambientCompatibleFrameSection (D K).sheaf T.val c := by
    simpa only [Units.val_one,one_smul] using
      (original_Coble_W_seam_every_native_row_calibrated_frame K i k U t tτ hτ T h₀ h₁ hEq)
  have hA := original_actual_W_chosen_tau_normal_unit_inverse_restricted_row K (v K) U t tτ hτ T.val h₁
  have hB := original_actual_Euler_seam_tensor_unit_inverse_restricted_pair_frame K p T.val h₀
  have h := original_coble_actual_W_named_normal_pair_comparison_trace K T.val c c' a b 1 hD hA hB
  simpa only [inv_one,Units.val_one] using h

end EPIPaperISexticProj.E0AlgebraicSpecialization
