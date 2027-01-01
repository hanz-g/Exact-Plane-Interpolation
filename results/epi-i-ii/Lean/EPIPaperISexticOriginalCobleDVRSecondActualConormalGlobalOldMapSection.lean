import EPIPaperISexticOriginalCobleDVRSecondActualConormalGlobalOldMap
import EPIActualNativePulledFrameUnit

/-! Map-level readback of the actual original old conormal reduction
on every true first-family open. The genuine included reduction
section lifts are sent by the same original adjunction, then pulled
along the actual Gamma. No old quotient chart or alternate frame is
chosen. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev i := originalCobleActualStrictTransformInclusion K
private abbrev j := originalCobleDVROldToFirst K v
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev p := originalCobleDVRSecondConormalOldReductionPush K v
private abbrev a := originalCobleDVRSecondConormalOldReductionAdjoint K v

private theorem old_reduction_adjoint_read (U : (F K v).Opens) (s : Γ((I K v).sheaf,U)) :
    (a K v).app ((j K v) ⁻¹ᵁ U) (actualNativePullSection (j K v) (I K v).sheaf U s) =
      (p K v).app U s := by
  let H := pullbackPushforwardAdjunction (j K v)
  have h : H.unit.app (I K v).sheaf≫(pushforward (j K v)).map (a K v)=p K v :=
    (H.homEquiv_unit (I K v).sheaf (D K).sheaf (a K v)).symm.trans
      (Equiv.apply_symm_apply (H.homEquiv (I K v).sheaf (D K).sheaf) (p K v))
  exact congrArg (fun f : (I K v).sheaf ⟶ (pushforward (j K v)).obj (D K).sheaf =>
    f.app U s) h

/-- The actual reduction sends the pulled ideal section to the pull
of its original old included reduction, before any choice of frames. -/
theorem original_Coble_DVR_second_conormal_global_old_map_section
    (U : (F K v).Opens) (s : Γ((I K v).sheaf,U)) :
    (originalCobleDVRSecondConormalGlobalOldMap K v).app ((c K v) ⁻¹ᵁ U)
      (actualNativePullSection (c K v) (I K v).sheaf U s) =
    actualNativePullSection (i K) (D K).sheaf ((j K v) ⁻¹ᵁ U) ((p K v).app U s) := by
  let V := (j K v) ⁻¹ᵁ U
  let W := (c K v) ⁻¹ᵁ U
  let t := actualNativePullSection (j K v) (I K v).sheaf U s
  let h₁ := actualNativePullSection_comp (j K v) (i K) (I K v).sheaf U s
  let h₂ := actual_native_pull_section_map (i K) (a K v) V t
  let h₃ := old_reduction_adjoint_read K v U s
  change ((Scheme.Modules.pullback (i K)).map (a K v)).app W
    (((pullbackComp (i K) (j K v)).inv.app (I K v).sheaf).app W
      (actualNativePullSection (c K v) (I K v).sheaf U s)) = _
  exact (congrArg (((Scheme.Modules.pullback (i K)).map (a K v)).app W).hom h₁).trans
    (h₂.trans (congrArg (actualNativePullSection (i K) (D K).sheaf V) h₃))

end EPIPaperISexticProj.E0AlgebraicSpecialization
