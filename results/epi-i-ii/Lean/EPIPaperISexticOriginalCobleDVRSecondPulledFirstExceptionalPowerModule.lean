import EPIPaperISexticOriginalCobleDVRSecondPulledFirstExceptionalRegularAtlas
import EPIActualNativeRegularIdealTensorPower

/-! Original weight-one ideal powers as actual native module
pullbacks, with the actual common insertion. All schemes and
projections are the same original first/second Coble family. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.IdealSheafData
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealTensorPower
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev Q := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev J₀ := originalCobleOldExceptionalIdeal K
private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev j := originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v

theorem original_coble_actual_second_pulled_first_exceptional_power_native_module (r : ℕ) :
    ∃ e : (pullback (π K v)).obj ((Q K v)^r).sheaf ≅ ((J K v)^r).sheaf,
      e.hom ≫ ((J K v)^r).sheafι = nativePulledIncludedIdeal (π K v) ((Q K v)^r) := by
  have h : ((Q K v)^r).comap (π K v) = (J K v)^r := comap_pow (Q K v) (π K v) r
  exact exists_native_pullback_regular_ideal_iso_of_atlases (π K v) ((Q K v)^r) ((J K v)^r) h
    (originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere K v r)
    (regular_principal_atlas_pow (J K v) (original_coble_actual_second_pulled_first_exceptional_regular_principal K v) r)

theorem original_coble_actual_second_first_exceptional_power_on_old_native_module (r : ℕ) :
    ∃ e : (pullback (j K v)).obj ((J K v)^r).sheaf ≅ ((J₀ K)^r).sheaf,
      e.hom ≫ ((J₀ K)^r).sheafι = nativePulledIncludedIdeal (j K v) ((J K v)^r) := by
  have hOld : RegularPrincipalAroundEveryPoint ((J₀ K)^r) := by
    intro y
    obtain ⟨U,hU,a,ha⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K y
    exact ⟨U,hU,a^r,(Commute.isRegular_iff (fun z => mul_comm (a^r) z)).mpr (ha r).1,(ha r).2⟩
  have h : ((J K v)^r).comap (j K v) = (J₀ K)^r :=
    (comap_pow (J K v) (j K v) r).trans
      (congrArg (fun I : (S K).IdealSheafData => I^r)
        (original_coble_actual_second_pulled_first_exceptional_on_old K v))
  exact exists_native_pullback_regular_ideal_iso_of_atlases (j K v) ((J K v)^r) ((J₀ K)^r) h
    (regular_principal_atlas_pow (J K v) (original_coble_actual_second_pulled_first_exceptional_regular_principal K v) r) hOld

end EPIPaperISexticProj.E0AlgebraicSpecialization
