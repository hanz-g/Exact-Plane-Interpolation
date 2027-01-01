import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamPhysicalLambda
import EPIPaperISexticOriginalCobleDVRSecondActualWOldIdealSameInclusionFrame

/-! Actual physical canonical Γ-seam frame: the comparison c is
chosen by the literal same-inclusion pullback ideal, not assumed.
The true physical ell and its unique value on the same actual common
affine therefore require no independent frame-compatibility premise. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev j := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev I := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev D := (originalCobleDVRSecondCentralGammaToW K (v K)).ker
private abbrev M := (D K).sheaf
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_actual_Euler_seam_chosen_physical_lambda_on_common_affine
    (i k : Fin 2) (U : (Y K).Opens)
    (a : O U.toScheme ≅ (I K).sheaf.restrict U.ι)
    (T : (W K).affineOpens) (h₀ : T.val≤originalActualEulerSeamCellOpen K i k)
    (h₁ : T.val≤(j K)⁻¹ᵁ U) :
    let c := originalActualWOldIdealImageFrame K (v K) U a
    let g₀ := (W K).presheaf.map (homOfLE h₀).op (originalActualEulerSeamCanonicalGenerator K i k)
    let g₁ := (W K).presheaf.map (homOfLE h₁).op
      ((j K).app U ((I K).sheafι.app U (ambientCompatibleFrameSection (I K).sheaf U a)))
    ∃ ell : Γ(W K,T.val), IsUnit ell ∧ g₁=ell*g₀ ∧
      (M K).presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection (M K) ((j K)⁻¹ᵁ U) c) =
        ell • (M K).presheaf.map (homOfLE h₀).op
          (ambientCompatibleFrameSection (M K) (originalActualEulerSeamCellOpen K i k)
            (originalActualEulerSeamCanonicalIdealFrame K i k)) ∧
      ∀ μ : Γ(W K,T.val), g₁=μ*g₀ → μ=ell :=
  original_actual_Euler_seam_physical_lambda_on_common_affine K i k U a
    (originalActualWOldIdealImageFrame K (v K) U a)
    (original_actual_W_old_ideal_image_frame_inclusion K (v K) U a) T h₀ h₁

end EPIPaperISexticProj.E0AlgebraicSpecialization
