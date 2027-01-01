import EPIPaperISexticOriginalCobleDVRSecondOriginalCentralUnionAndSeam
import EPIPaperISexticOriginalCobleDVRFirstExceptionalIdealSpecialization

/-! The literal pulled first exceptional ideal of the original second
total family specializes on the actual original old inclusion to
the same original old exceptional ideal. No comparison with an
arbitrary marked family or a different closed old fibre. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev x := originalCobleDVRSecondCentralOldInclusion K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev j := x K v ≫ c K v

abbrev originalCobleDVRSecondPulledFirstExceptionalIdeal : (Y K v).IdealSheafData :=
  (originalCobleDVRFirstMarkedExceptionalIdeal K v).comap (π K v)

theorem original_coble_actual_old_inclusion_to_first :
    j K v ≫ π K v = originalCobleDVROldToFirst K v := by
  have h := (originalCobleDVRSecondCentralOverOld_cartesian K v).w
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun z => x K v ≫ z) h).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun z => z ≫ originalCobleDVROldToFirst K v)
          (originalCobleDVRSecondCentralOldInclusion_over_old K v)).trans (Category.id_comp _))))

theorem original_coble_actual_second_pulled_first_exceptional_on_old :
    (originalCobleDVRSecondPulledFirstExceptionalIdeal K v).comap (j K v) =
      originalCobleOldExceptionalIdeal K :=
  (comap_comp (originalCobleDVRFirstMarkedExceptionalIdeal K v) (j K v) (π K v)).symm.trans
    ((congrArg (fun z : S K ⟶ F K v =>
      (originalCobleDVRFirstMarkedExceptionalIdeal K v).comap z)
      (original_coble_actual_old_inclusion_to_first K v)).trans
      (originalCobleDVRFirstMarkedExceptionalIdeal_specializes K v))

end EPIPaperISexticProj.E0AlgebraicSpecialization
