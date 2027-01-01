import EPIPaperISexticOriginalCobleDVRSecondCenter
import EPIActualModulePointwiseLift
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! The actual native global morphism from the first-family
centre-conormal to the old Γ-conormal. Construct the actual reduction
of included ideal sheaves by pointwise lifting over every open, then
take its true adjoint and pull back along Γ. Retain the included
section readback. No global exactness or bundle splitting asserted. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualModulePointwiseLift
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
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private abbrev oldBaseMap :
    (I K v).sheaf ⟶ (pushforward (j K v)).obj (O (Y K)) :=
  (I K v).sheafι ≫ SheafOfModules.unitToPushforwardObjUnit
    (F := TopologicalSpace.Opens.map (j K v).base) (j K v).toRingCatSheafHom

private abbrev oldIncl :
    (pushforward (j K v)).obj (D K).sheaf ⟶ (pushforward (j K v)).obj (O (Y K)) :=
  (pushforward (j K v)).map (D K).sheafι

private theorem old_reduction_mem_sections (U : (F K v).Opens) (s : Γ((I K v).sheaf,U)) :
    (j K v).app U ((I K v).sheafι.app U s) ∈ (D K).sections ((j K v) ⁻¹ᵁ U) := by
  let _ : IsClosedImmersion (c K v) := originalCobleDVRSecondCenter_isClosedImmersion K v
  have hz : (c K v).app U ((I K v).sheafι.app U s)=0 :=
    (c K v).mem_ker_sections_iff.mp ((I K v).sheafι_app_mem U s)
  apply (D K).mem_sections_iff.mpr
  change (i K).app ((j K v) ⁻¹ᵁ U) ((j K v).app U ((I K v).sheafι.app U s))=0
  exact hz

private theorem exists_old_reduction_push :
    ∃ h : (I K v).sheaf ⟶ (pushforward (j K v)).obj (D K).sheaf,
      h≫oldIncl K v=oldBaseMap K v := by
  refine exists_native_factor_of_every_open (oldBaseMap K v) (oldIncl K v) ?_ ?_
  · intro U
    exact (D K).sheafι_app_injective ((j K v) ⁻¹ᵁ U)
  · intro U s
    let r := (j K v).app U ((I K v).sheafι.app U s)
    let hr := old_reduction_mem_sections K v U s
    refine ⟨(D K).sectionMk r hr,?_⟩
    change (D K).sheafι.app ((j K v) ⁻¹ᵁ U) ((D K).sectionMk r hr)=r
    exact (D K).sheafι_app_sectionMk r hr

/-- The actual included ideal reduction to the native pushforward of
the original old Γ ideal. -/
def originalCobleDVRSecondConormalOldReductionPush :
    (I K v).sheaf ⟶ (pushforward (j K v)).obj (D K).sheaf :=
  Classical.choose (exists_old_reduction_push K v)

theorem original_Coble_DVR_second_conormal_old_reduction_push_factor :
    originalCobleDVRSecondConormalOldReductionPush K v≫oldIncl K v=oldBaseMap K v :=
  Classical.choose_spec (exists_old_reduction_push K v)

theorem original_Coble_DVR_second_conormal_old_reduction_push_read
    (U : (F K v).Opens) (s : Γ((I K v).sheaf,U)) :
    (D K).sheafι.app ((j K v) ⁻¹ᵁ U)
      ((originalCobleDVRSecondConormalOldReductionPush K v).app U s)=
        (j K v).app U ((I K v).sheafι.app U s) :=
  congrArg (fun f : (I K v).sheaf ⟶ (pushforward (j K v)).obj (O (Y K)) =>
    Scheme.Modules.Hom.app f U s) (original_Coble_DVR_second_conormal_old_reduction_push_factor K v)

/-- The true pullback adjoint to the actual old reduction. -/
def originalCobleDVRSecondConormalOldReductionAdjoint :
    (pullback (j K v)).obj (I K v).sheaf ⟶ (D K).sheaf :=
  ((pullbackPushforwardAdjunction (j K v)).homEquiv _ _).symm
    (originalCobleDVRSecondConormalOldReductionPush K v)

/-- The actual morphism between the two genuine closed-pullback ideal
modules on the SAME Γ, retaining the actual composition of inclusions. -/
def originalCobleDVRSecondConormalGlobalOldMap :
    (pullback (c K v)).obj (I K v).sheaf ⟶ (pullback (i K)).obj (D K).sheaf :=
  (pullbackComp (i K) (j K v)).inv.app (I K v).sheaf ≫
    (pullback (i K)).map (originalCobleDVRSecondConormalOldReductionAdjoint K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
