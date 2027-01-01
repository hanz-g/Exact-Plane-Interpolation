import EPIPaperISexticOriginalCobleDVRFirstGenericBlowupCover
import EPIPaperISexticOriginalCobleDVRFirstGenericBlowupOpenArrow
import EPIPaperISexticOriginalCobleDVRFirstExceptionalPowerAtlas
import BiranIIRegularPrincipalIdealOpenCover

/-! The original marked exceptional powers remain regular-principal
on the actual marked generic blowup, using only the genuine open
immersion into the same first family. No assumption of flatness
for the blowup projection. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open EPI.ActualNativeRegularIdealPullback BiranII.RegularPrincipalIdealOpenCover
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev j := originalCobleDVRFirstGenericBlowupToFirst K v
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev D := originalCobleDVRFirstGenericExceptionalIdeal K v

theorem original_Coble_actual_generic_exceptional_power_comap (m : ℕ) :
    ((J K v)^m).comap (j K v) = (D K v)^m :=
  (comap_pow (J K v) (j K v) m).trans
    (congrArg (fun L : (OriginalCobleDVRFirstGenericBlowup K v).IdealSheafData => L^m)
      (originalCobleDVRFirstGenericExceptionalIdeal_exact K v))

theorem original_Coble_actual_generic_exceptional_power_regular_principal (m : ℕ) :
    RegularPrincipalAroundEveryPoint ((D K v)^m) := by
  let _ : IsOpenImmersion (j K v) := originalCobleDVRFirstGenericBlowupToFirst_isOpenImmersion K v
  let _ : Flat (j K v) := inferInstance
  exact (original_Coble_actual_generic_exceptional_power_comap K v m) ▸
    regular_principal_ideal_of_flat_pullback (j K v) ((J K v)^m)
      (originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere K v m)

end EPIPaperISexticProj.E0AlgebraicSpecialization
