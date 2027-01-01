import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientIdealNativePairs
import EPIPaperISexticOriginalCobleDVRSecondWIdealOnOld

/-! Actual old-component ambient ideal cuts out the same original
Gamma on the genuine W. This is an equality of image ideals; the
ambient W ideal module is retained separately for its normal line. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev j := originalCobleDVRSecondCentralOldInclusion K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToSecond K v
private abbrev w₀ := originalCobleDVRSecondGlobalWToCentral K v
private abbrev s := originalCobleDVRSecondCentralGammaToW K v
private abbrev J := originalCobleDVRSecondActualOldAmbientIdeal K v

theorem original_coble_actual_old_ambient_ideal_on_global_W :
    (J K v).comap (w K v) = (s K v).ker := by
  let _ : IsClosedImmersion (j K v) :=
    originalCobleDVRSecondCentralOldInclusion_isClosedImmersion K v
  let _ : IsClosedImmersion (c K v) :=
    originalCobleDVRSecondCentralToGlobal_isClosedImmersion K v
  let _ : IsClosedImmersion (j K v≫c K v) := IsClosedImmersion.comp _ _
  have hJ : (J K v).comap (c K v)=(j K v).ker := by
    have h : IsPullback (j K v) (𝟙 (OriginalCobleGluedOldArm K)) (c K v) (j K v≫c K v) :=
      IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
    exact (EPIPaperISexticProj.E0AlgebraicSpecialization.ker_cartesian_closed (j K v≫c K v) h).symm
  have hS : (s K v).ker=(j K v).ker.comap (w₀ K v) :=
    EPIPaperISexticProj.E0AlgebraicSpecialization.ker_cartesian_closed (j K v)
      (originalCobleDVRSecondCentralGammaSeam_cartesian K v).flip
  calc
    _ = (J K v).comap (w₀ K v≫c K v) := congrArg (fun f => (J K v).comap f)
      (originalCobleDVRSecondGlobalWToCentral_over_ambient K v).symm
    _ = ((J K v).comap (c K v)).comap (w₀ K v) := comap_comp _ _ _
    _ = (j K v).ker.comap (w₀ K v) := congrArg (fun D => D.comap (w₀ K v)) hJ
    _ = _ := hS.symm
end EPIPaperISexticProj.E0AlgebraicSpecialization
