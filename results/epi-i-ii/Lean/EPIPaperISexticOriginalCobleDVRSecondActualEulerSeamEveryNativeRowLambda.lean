import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamChosenPhysicalLambda
import EPIPaperISexticOriginalCobleDVRSecondActualEveryNativeRowNormalFrames

/-! Literal physical seam scale on any actual chosen Euler native row:
the numerator is exactly the restricted actual τ/t section. The frame
is the same physical τ-normalized pair as the genuine normal product.
No arbitrary frame-comparison premise, no new curve or marked family. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame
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

theorem original_actual_Euler_seam_every_native_row_lambda
    (i k : Fin 2) (U : (F K).affineOpens) (t tτ : actualReesIndex (I K U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K (v K) U)
    (T : (W K).affineOpens) (h₀ : T.val≤C K i k)
    (h₁ : T.val≤(j K)⁻¹ᵁ (V K U t).val) :
    let A := (V K U t).val
    let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K (v K) U t tτ hτ
    let c := originalActualWOldIdealImageFrame K (v K) A a
    let g₀ := (W K).presheaf.map (homOfLE h₀).op (originalActualEulerSeamCanonicalGenerator K i k)
    let g₁ := (W K).presheaf.map (homOfLE h₁).op ((j K).app A (z K U t tτ))
    ∃ ell : Γ(W K,T.val), IsUnit ell ∧ g₁=ell*g₀ ∧
      (D K).sheaf.presheaf.map (homOfLE h₁).op
        (ambientCompatibleFrameSection (D K).sheaf ((j K)⁻¹ᵁ A) c)=
        ell • ((D K).sheaf.presheaf.map (homOfLE h₀).op
          (ambientCompatibleFrameSection (D K).sheaf (C K i k)
            (originalActualEulerSeamCanonicalIdealFrame K i k))) ∧
      ∀ μ : Γ(W K,T.val), g₁=μ*g₀ → μ=ell := by
  let A := (V K U t).val
  let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K (v K) U t tτ hτ
  let X := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
  let g₁ := (W K).presheaf.map (homOfLE h₁).op ((j K).app A (z K U t tτ))
  let r := (W K).presheaf.map (homOfLE h₁).op
      ((j K).app A (X.sheafι.app A (ambientCompatibleFrameSection X.sheaf A a)))
  have hr : r=g₁ :=
    congrArg ((W K).presheaf.map (homOfLE h₁).op).hom
      (congrArg ((j K).app A).hom
        (original_actual_every_native_row_ambient_frame_included_values K (v K) U t tτ hτ).1)
  obtain ⟨ell,hunit,hEq,hNative,hUnique⟩ :=
    original_actual_Euler_seam_chosen_physical_lambda_on_common_affine K i k A a T h₀ h₁
  exact ⟨ell,hunit,hr.symm.trans hEq,hNative,fun μ hμ => hUnique μ (hr.trans hμ)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
