import EPIPaperISexticOriginalCobleDVRSecondOriginalGlobalReesGlue
import EPIPaperISexticOriginalCobleDVRSecondExceptionalOverGammaCartesian

/-! The full exceptional pullback of the glued original second Rees
along the actual old strict Γ inclusion. All native exceptional maps
are its Cartesian local charts. Its kernel agrees with the global
exceptional ideal already fixed by the same centre. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev i := originalCobleDVRSecondCenterInclusion K v

abbrev OriginalCobleDVRSecondGlobalExceptionalOverGamma := pullback (π K v) (i K v)

abbrev originalCobleDVRSecondGlobalWToSecond :
    OriginalCobleDVRSecondGlobalExceptionalOverGamma K v ⟶ OriginalCobleDVRSecondGlobalRees K v :=
  pullback.fst (π K v) (i K v)

abbrev originalCobleDVRSecondGlobalWToGamma :
    OriginalCobleDVRSecondGlobalExceptionalOverGamma K v ⟶ OriginalCobleActualStrictTransform K :=
  pullback.snd (π K v) (i K v)

theorem originalCobleDVRSecondGlobalW_same_kernel :
    (originalCobleDVRSecondGlobalWToSecond K v).ker =
      (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker := by
  let _ : IsClosedImmersion (i K v) := originalCobleDVRSecondCenter_isClosedImmersion K v
  have h : (originalCobleDVRSecondGlobalWToSecond K v).ker =
      (originalCobleDVRSecondCenter K v).comap (π K v) :=
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (i K v) (π K v)
  exact h.trans (originalCobleDVRSecondGlobalExceptionalIdeal K v).symm

private theorem original_coble_global_native_exceptional_comp
    (U : (originalCobleDVRFirstGlued K v).affineOpens) :
    originalCobleDVRSecondGlobalReesChart K v U ≫ π K v =
      reesProjToBaseSpec ((originalCobleDVRSecondCenter K v).ideal U) ≫ U.property.fromSpec :=
  (originalCobleDVRSecondGlobalReesChart_cartesian K v U).w.symm.trans
    (originalCobleDVRSecondNativeAffineRees_over_first K v U)

private theorem original_coble_global_native_W_comm
    (U : (originalCobleDVRFirstGlued K v).affineOpens) :
    (nativeExceptionalFibreToProj ((originalCobleDVRSecondCenter K v).ideal U) ≫
        originalCobleDVRSecondGlobalReesChart K v U) ≫ π K v =
      originalCobleDVRSecondExceptionalOverGamma K v U ≫ i K v := by
  let inc := nativeExceptionalFibreToProj ((originalCobleDVRSecondCenter K v).ideal U)
  exact (Category.assoc _ _ _).trans ((congrArg (fun a => inc ≫ a)
    (original_coble_global_native_exceptional_comp K v U)).trans
    (originalCobleDVRSecondExceptionalOverGamma_cartesian K v U).w)

def originalCobleDVRSecondNativeExceptionalToGlobalW
    (U : (originalCobleDVRFirstGlued K v).affineOpens) :
    NativeExceptionalFibre ((originalCobleDVRSecondCenter K v).ideal U) ⟶
      OriginalCobleDVRSecondGlobalExceptionalOverGamma K v :=
  pullback.lift
    (nativeExceptionalFibreToProj ((originalCobleDVRSecondCenter K v).ideal U) ≫
      originalCobleDVRSecondGlobalReesChart K v U)
    (originalCobleDVRSecondExceptionalOverGamma K v U)
    (original_coble_global_native_W_comm K v U)

theorem originalCobleDVRSecondNativeExceptionalToGlobalW_over_Gamma
    (U : (originalCobleDVRFirstGlued K v).affineOpens) :
    originalCobleDVRSecondNativeExceptionalToGlobalW K v U ≫
      originalCobleDVRSecondGlobalWToGamma K v = originalCobleDVRSecondExceptionalOverGamma K v U :=
  pullback.lift_snd _ _ _

theorem originalCobleDVRSecondNativeExceptionalToGlobalW_cartesian
    (U : (originalCobleDVRFirstGlued K v).affineOpens) :
    IsPullback (nativeExceptionalFibreToProj ((originalCobleDVRSecondCenter K v).ideal U))
      (originalCobleDVRSecondNativeExceptionalToGlobalW K v U)
      (originalCobleDVRSecondGlobalReesChart K v U) (originalCobleDVRSecondGlobalWToSecond K v) := by
  let a := originalCobleDVRSecondNativeExceptionalToGlobalW K v U
  let t := originalCobleDVRSecondGlobalReesChart K v U
  let b := nativeExceptionalFibreToProj ((originalCobleDVRSecondCenter K v).ideal U)
  let s := originalCobleDVRSecondGlobalWToSecond K v
  let g := originalCobleDVRSecondGlobalWToGamma K v
  have hRight := original_coble_global_native_exceptional_comp K v U
  have hLeft : a ≫ g = originalCobleDVRSecondExceptionalOverGamma K v U :=
    originalCobleDVRSecondNativeExceptionalToGlobalW_over_Gamma K v U
  have hOut : IsPullback b (a ≫ g) (t ≫ π K v) (i K v) :=
    (congrArg₂ (fun f q => IsPullback b f q (i K v)) hLeft hRight).mpr
      (originalCobleDVRSecondExceptionalOverGamma_cartesian K v U)
  have hTop : b ≫ t = a ≫ s := (pullback.lift_fst _ _ _).symm
  have hBottom : IsPullback s g (π K v) (i K v) :=
    IsPullback.of_hasPullback _ _
  exact IsPullback.of_bot hOut hTop hBottom

end EPIPaperISexticProj.E0AlgebraicSpecialization
