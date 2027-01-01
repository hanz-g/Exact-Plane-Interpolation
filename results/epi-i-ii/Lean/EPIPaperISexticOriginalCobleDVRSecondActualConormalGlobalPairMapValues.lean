import EPIPaperISexticOriginalCobleDVRSecondActualConormalGlobalTauSection
import EPIPaperISexticOriginalCobleDVRSecondActualConormalGlobalOldMapSection
import EPIPaperISexticOriginalCobleDVRSecondActualOldConormalGeneratorBasis
import EPIPaperISexticOriginalCobleDVRSecondActualConormalPairBasis

/-! Typed section-value maps on the very same original Gamma pair
opens, separated from the categorical native exactness criterion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
private abbrev t := originalCobleDVRSecondConormalGlobalTauArrow K v
private abbrev p := originalCobleDVRSecondConormalGlobalOldMap K v
private abbrev T := OriginalCobleDVRSecondCentralPairIndex K v
private abbrev W (r : T K v) := originalCobleDVRSecondActualConormalPairChartOpen K v r
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K v)).obj (I K v).sheaf
private abbrev N : (G K).Modules :=
  (Scheme.Modules.pullback (originalCobleActualStrictTransformInclusion K)).obj
    (originalCobleStrictTransformIdeal K).sheaf

def originalCobleDVRSecondActualConormalTauPulledSection (r : T K v) : Γ(M K v,W K v r) :=
  actualNativePullSection (c K v) (I K v).sheaf r.U.val
    (originalCobleDVRSecondActualConormalPairSection K v r ⟨r.tτ.val,r.tτ.property.1⟩)

def originalCobleDVRSecondActualConormalGPulledSection (r : T K v) : Γ(M K v,W K v r) :=
  actualNativePullSection (c K v) (I K v).sheaf r.U.val
    (originalCobleDVRSecondActualConormalPairSection K v r ⟨r.tg.val,r.tg.property.1⟩)

private abbrev sτ := originalCobleDVRSecondActualConormalTauPulledSection K v
private abbrev sg := originalCobleDVRSecondActualConormalGPulledSection K v

private theorem tau_restrict_pair (r : T K v) :
    (I K v).sheaf.presheaf.map r.U.val.leTop.op (originalCobleDVRSecondConormalTauSection K v) =
    originalCobleDVRSecondActualConormalPairSection K v r ⟨r.tτ.val,r.tτ.property.1⟩ := by
  let s : Γ((I K v).sheaf,⊤) := originalCobleDVRSecondConormalTauSection K v
  let z : Γ((I K v).sheaf,r.U.val) :=
    originalCobleDVRSecondActualConormalPairSection K v r ⟨r.tτ.val,r.tτ.property.1⟩
  apply (I K v).sheafι_app_injective r.U.val
  have h₀ : (I K v).sheafι.app r.U.val ((I K v).sheaf.presheaf.map r.U.val.leTop.op s) =
      (F K v).presheaf.map r.U.val.leTop.op ((I K v).sheafι.app ⊤ s) :=
    (I K v).sheafι_app_map r.U.val.leTop s
  have h₁ : (I K v).sheafι.app ⊤ s = originalCobleDVRFirstGlobalParameter K v :=
    (I K v).sheafι_app_sectionMk _ _
  have h₂ : (F K v).presheaf.map r.U.val.leTop.op (originalCobleDVRFirstGlobalParameter K v) =
      r.tτ.val :=
    (show (F K v).presheaf.map r.U.val.leTop.op (originalCobleDVRFirstGlobalParameter K v) =
      originalCobleDVRSecondAffineTau K v r.U from rfl).trans r.tau_eq.symm
  have h₃ : (I K v).sheafι.app r.U.val z=r.tτ.val :=
    (I K v).sheafι_app_sectionMk _ _
  exact h₀.trans ((congrArg ((F K v).presheaf.map r.U.val.leTop.op).hom h₁).trans
    (h₂.trans h₃.symm))

theorem original_Coble_DVR_second_actual_conormal_tau_pair_value (r : T K v) :
    (t K v).app (W K v r) (1 : Γ(G K,W K v r)) = sτ K v r := by
  let pull : Γ((I K v).sheaf,r.U.val) → Γ(M K v,W K v r) :=
    actualNativePullSection (c K v) (I K v).sheaf r.U.val
  have h : (t K v).app (W K v r) (1 : Γ(G K,W K v r)) =
      pull ((I K v).sheaf.presheaf.map r.U.val.leTop.op (originalCobleDVRSecondConormalTauSection K v)) :=
    original_Coble_DVR_second_conormal_global_tau_on_open K v r.U.val
  exact h.trans (congrArg pull (tau_restrict_pair K v r))

/-- The literal image of the second native generator under the actual
old map generates the old conormal, on the same original open. -/
theorem original_Coble_DVR_second_actual_conormal_g_image_basis (r : T K v) :
    Function.Bijective (fun a : Γ(G K,W K v r) => a • (p K v).app (W K v r) (sg K v r)) := by
  let V := originalCobleDVRSecondAffineOldOpen K v r.U
  let x : Γ((I K v).sheaf,r.U.val) :=
    originalCobleDVRSecondActualConormalPairSection K v r ⟨r.tg.val,r.tg.property.1⟩
  let w : Γ(N K,W K v r) :=
    actualNativePullSection (originalCobleActualStrictTransformInclusion K)
      (originalCobleStrictTransformIdeal K).sheaf V.val
      ((originalCobleDVRSecondConormalOldReductionPush K v).app r.U.val x)
  have hRead : (p K v).app (W K v r) (sg K v r)=w :=
    original_Coble_DVR_second_conormal_global_old_map_section K v r.U.val x
  have hB : Function.Bijective (fun a : Γ(G K,W K v r) => a • w) :=
    original_Coble_DVR_second_actual_old_conormal_g_basis K v r
  exact (congrArg Function.Bijective
    (funext fun a : Γ(G K,W K v r) => congrArg (a • ·) hRead)).mpr hB

end EPIPaperISexticProj.E0AlgebraicSpecialization
