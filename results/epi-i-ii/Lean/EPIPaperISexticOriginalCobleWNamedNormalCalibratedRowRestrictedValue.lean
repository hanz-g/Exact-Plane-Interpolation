import EPIPaperISexticOriginalCobleWNamedNormalCalibratedRowValue
import EPIPaperISexticOriginalCobleWNamedBidegreeRestrictedFrameValue

/-! On the SAME physical native row and true smaller Euler open the
calibrated normal comparison sends the actual restricted ambient pulled
generator section to the exact named cover-frame section. This removes
the frame-to-section elaboration from the final coherent power theorem,
but retains the literal original seam graph hEq and all original objects. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualPullbackOpenFrame EPI.ActualNativeAmbientHomCoefficientOverlap
open EPI.ActualSiteTensorSection EPI.ActualNativeNormalPairInverseCancellation
open OriginalWNativeHomGeometry
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualNativeLaurentChartReadback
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

private abbrev nf := originalCobleWNamedBidegreeDegreeSectionFrames K (v K) (pz K)
set_option maxRecDepth 1600 in
theorem original_Coble_W_named_normal_calibrated_row_restricted_value
    (i k : Fin 2) (U : (F K).affineOpens) (t tτ : actualReesIndex (I K U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K (v K) U)
    (T : (W K).affineOpens) (h₀ : T.val≤C K i k)
    (h₁ : T.val≤(j K)⁻¹ᵁ (V K U t).val)
    (hEq : (W K).presheaf.map (homOfLE h₁).op ((j K).app (V K U t).val (z K U t tτ)) =
      (W K).presheaf.map (homOfLE h₀).op (originalActualEulerSeamCanonicalGenerator K i k)) :
    let A := (V K U t).val
    let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K (v K) U t tτ hτ
    let s := ambientCompatibleFrameSection (N K) ((j K)⁻¹ᵁ A)
      (pullbackOpenFrame (j K) A (J K).sheaf b)
    (originalActualWNamedNormalPairComparison K).hom.app T.val
      ((N K).presheaf.map (homOfLE h₁).op s) =
      (nf K 2 1).on (ULift.up i,ULift.up k) T.val h₀ := by
  let A := (V K U t).val
  let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K (v K) U t tτ hτ
  let e := pullbackOpenFrame (j K) A (J K).sheaf b
  let a := restrictNativeFrame (N K) (homOfLE h₁) e
  let p : Cell.{u} := (ULift.up i,ULift.up k)
  let f := originalCobleWNamedBidegreeCellFrame K (v K) (pz K) 2 1 i k
  let ell := restrictNativeFrame (L K) (homOfLE h₀) f
  let E := originalActualWNamedNormalPairComparison K
  have hA : ambientCompatibleFrameSection (N K) T.val a =
      (N K).presheaf.map (homOfLE h₁).op
        (ambientCompatibleFrameSection (N K) ((j K)⁻¹ᵁ A) e) :=
    actual_over_site_frame_section_restrict (N K) h₁ e
  have hF : ambientCompatibleFrameSection (L K) T.val ell = (nf K 2 1).on p T.val h₀ :=
    original_Coble_W_named_degree_restricted_cell_frame_value K (v K) (pz K) 2 1 p T.val h₀
  exact (congrArg (E.hom.app T.val).hom hA.symm).trans
    ((original_Coble_W_named_normal_calibrated_row_value K i k U t tτ hτ T h₀ h₁ hEq).trans hF)

end EPIPaperISexticProj.E0AlgebraicSpecialization
