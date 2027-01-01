import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamEveryNativeRowLambda

/-! A calibrated physical native row has the canonical D-frame on
the actual common affine precisely when its literal τ/row generator
equals the literal canonical graph generator there. This uses the
unique unit of the verified physical comparison. It does not assert
every arbitrary row has unit one. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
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

theorem original_Coble_W_seam_every_native_row_calibrated_frame
    (i k : Fin 2) (U : (F K).affineOpens) (t tτ : actualReesIndex (I K U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K (v K) U)
    (T : (W K).affineOpens) (h₀ : T.val≤C K i k)
    (h₁ : T.val≤(j K)⁻¹ᵁ (V K U t).val)
    (hEq : (W K).presheaf.map (homOfLE h₁).op ((j K).app (V K U t).val (z K U t tτ)) =
      (W K).presheaf.map (homOfLE h₀).op (originalActualEulerSeamCanonicalGenerator K i k)) :
    let A := (V K U t).val
    let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K (v K) U t tτ hτ
    let c := originalActualWOldIdealImageFrame K (v K) A a
    ambientCompatibleFrameSection (D K).sheaf T.val (restrictNativeFrame (D K).sheaf (homOfLE h₁) c) =
      ambientCompatibleFrameSection (D K).sheaf T.val (restrictNativeFrame (D K).sheaf (homOfLE h₀)
        (originalActualEulerSeamCanonicalIdealFrame K i k)) := by
  let A := (V K U t).val
  let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K (v K) U t tτ hτ
  let c := originalActualWOldIdealImageFrame K (v K) A a
  let e := originalActualEulerSeamCanonicalIdealFrame K i k
  obtain ⟨ell,_,_,hFrame,hUnique⟩ :=
    original_actual_Euler_seam_every_native_row_lambda K i k U t tτ hτ T h₀ h₁
  have hOne : ell=1 := (hUnique 1 (hEq.trans (one_mul _).symm)).symm
  rw [hOne,one_smul] at hFrame
  exact (actual_over_site_frame_section_restrict (D K).sheaf h₁ c).trans
    (hFrame.trans (actual_over_site_frame_section_restrict (D K).sheaf h₀ e).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
