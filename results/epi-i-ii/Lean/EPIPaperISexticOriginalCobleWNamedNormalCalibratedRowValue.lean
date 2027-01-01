import EPIPaperISexticOriginalCobleWNamedNormalCalibratedRowCoefficient

/-! Exact map-level form of the strict calibrated coefficient one for the chosen original normal iso. Required by coherent named power transport. -/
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
theorem original_Coble_W_named_normal_calibrated_row_value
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
    (originalActualWNamedNormalPairComparison K).hom.app T.val
      (ambientCompatibleFrameSection (N K) T.val a)=
    ambientCompatibleFrameSection (L K) T.val ell := by
  let A := (V K U t).val
  let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K (v K) U t tτ hτ
  let a := restrictNativeFrame (N K) (homOfLE h₁) (pullbackOpenFrame (j K) A (J K).sheaf b)
  let ell := restrictNativeFrame (L K) (homOfLE h₀)
    (originalCobleWNamedBidegreeCellFrame K (v K) (pz K) (2:ℤ) 1 i k)
  let E := originalActualWNamedNormalPairComparison K
  have h : ambientNativeHomFrameCoefficient E.hom T.val a ell=1 :=
    original_Coble_W_named_normal_calibrated_row_coefficient K i k U t tτ hτ T h₀ h₁ hEq
  exact (actual_native_ambient_Hom_frame_value E.hom T.val a ell).trans
    ((congrArg (fun c : Γ(W K,T.val) => c • ambientCompatibleFrameSection (L K) T.val ell) h).trans
      (one_smul _ _))

end EPIPaperISexticProj.E0AlgebraicSpecialization
