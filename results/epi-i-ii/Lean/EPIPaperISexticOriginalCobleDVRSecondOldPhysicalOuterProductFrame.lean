import EPIPaperISexticOriginalCobleOldExtendingTargetInsertionData
import EPIPaperISexticOriginalCobleDVRSecondActualOldGPairPreimage
import EPIActualNativeSectionFrameRestrictionIdentity

/-! The old outer extending-product frame on the actual first affine
old cut is the literal reduced corrected g to power q times the
actual inner marked product frame. The exact relative section
is retained, not a numerical divisor-class equality. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualOpenModuleFrame EPI.ActualIdealTimesRegularFrame EPI.ActualNativeRegularProductPullback
open EPI.ActualNativeSectionSubopenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev P := OriginalCobleDVRSecondCentralPairIndex K v
private abbrev Wₐ (r : P K v) := originalCobleDVRSecondAffineOldOpen K v r.U
private abbrev W (r : P K v) := (Wₐ K v r).val
private abbrev g (r : P K v) := originalCobleDVRSecondAffineReduction K v r.U r.tg.val
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev N (d q : ℕ) := originalCobleOldActualInnerProduct K d q
private abbrev B (d q : ℕ) := originalCobleOldActualExtendingProduct K d q

private theorem old_corrected_g_power_span (r : P K v)
    (h : (D K).ideal (Wₐ K v r) = Ideal.span (Set.singleton (g K v r))) (q : ℕ) :
    ((D K)^q).ideal (Wₐ K v r) = Ideal.span (Set.singleton ((g K v r)^q)) := by
  change ((D K).ideal (Wₐ K v r))^q = _
  rw [h]
  exact Ideal.span_singleton_pow (g K v r) q

def originalCobleActualOldPhysicalExtendingOuterFrame
    (r : P K v) (d q : ℕ)
    (hg : IsSMulRegular Γ(Old K,W K v r) (g K v r))
    (hΓ : (D K).ideal (Wₐ K v r) = Ideal.span (Set.singleton (g K v r)))
    (b : O (W K v r).toScheme ≅ (N K d q).restrict (W K v r).ι) :
    O (W K v r).toScheme ≅ (B K d q).restrict (W K v r).ι :=
  let h := exists_actualIdealTimesModule_regular_frame ((D K)^q) (N K d q) (Wₐ K v r)
    ((g K v r)^q) (IsSMulRegular.pow q hg) (old_corrected_g_power_span K v r hΓ q) b
  frameIso (B K d q) (W K v r) (Classical.choose h) (Classical.choose_spec h).2

theorem original_Coble_actual_old_physical_extending_outer_frame_inclusion
    (r : P K v) (d q : ℕ)
    (hg : IsSMulRegular Γ(Old K,W K v r) (g K v r))
    (hΓ : (D K).ideal (Wₐ K v r) = Ideal.span (Set.singleton (g K v r)))
    (b : O (W K v r).toScheme ≅ (N K d q).restrict (W K v r).ι) :
    (productι ((D K)^q) (N K d q)).app (W K v r)
      (ambientCompatibleFrameSection (B K d q) (W K v r)
        (originalCobleActualOldPhysicalExtendingOuterFrame K v r d q hg hΓ b)) =
        (g K v r)^q • ambientCompatibleFrameSection (N K d q) (W K v r) b := by
  let h := exists_actualIdealTimesModule_regular_frame ((D K)^q) (N K d q) (Wₐ K v r)
    ((g K v r)^q) (IsSMulRegular.pow q hg) (old_corrected_g_power_span K v r hΓ q) b
  let s := Classical.choose h
  let hs := Classical.choose_spec h
  have hF : originalCobleActualOldPhysicalExtendingOuterFrame K v r d q hg hΓ b =
      frameIso (B K d q) (W K v r) s hs.2 := rfl
  exact (congrArg ((productι ((D K)^q) (N K d q)).app (W K v r)).hom
    ((congrArg (ambientCompatibleFrameSection (B K d q) (W K v r)) hF).trans
      (actual_section_frame_ambient_value (B K d q) (W K v r) s hs.2))).trans hs.1

end EPIPaperISexticProj.E0AlgebraicSpecialization
