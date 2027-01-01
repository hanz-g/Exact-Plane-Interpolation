import EPIActualNativeRegularIdealPullbackAtlases
import EPIPaperISexticOriginalCobleDVRSecondExtendingOldIdealPowers
import EPIPaperISexticOriginalCobleDVRSecondOriginalCentralUnionAndSeam
import EPIPaperISexticOriginalCobleDVRFirstExceptionalPowerAtlas

/-! The source of the original native extending morphism on the same
actual old central component is the old labelled exceptional ideal
module to power t. The proof compares native inclusions, not just
their underlying image ideals. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev Old := OriginalCobleGluedOldArm K
private abbrev x := originalCobleDVRSecondCentralOldInclusion K v
private abbrev z := originalCobleDVRSecondCentralToGlobal K v
private abbrev j := originalCobleDVROldToFirst K v
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev J₀ := originalCobleOldExceptionalIdeal K

private theorem markedPower_comap_old (t : ℕ) :
    ((J K v)^t).comap (j K v) = (J₀ K)^t :=
  (comap_pow (J K v) (j K v) t).trans
    (congrArg (fun I : (Old K).IdealSheafData => I^t)
      (originalCobleDVRFirstMarkedExceptionalIdeal_specializes K v))

private theorem oldExceptionalPower_atlas (t : ℕ) :
    RegularPrincipalAroundEveryPoint ((J₀ K)^t) := by
  intro y
  obtain ⟨V,hy,b,hb⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K y
  have hr : IsRegular (b^t) :=
    (Commute.isRegular_iff (fun r => mul_comm (b^t) r)).mpr (hb t).1
  exact ⟨V,hy,b^t,hr,(hb t).2⟩

theorem originalCobleDVRFirst_actual_old_J_power_module_comparison (t : ℕ) :
    ∃ e : (pullback (j K v)).obj ((J K v)^t).sheaf ≅ ((J₀ K)^t).sheaf,
      e.hom ≫ ((J₀ K)^t).sheafι = nativePulledIncludedIdeal (j K v) ((J K v)^t) :=
  exists_native_pullback_regular_ideal_iso_of_atlases (j K v) ((J K v)^t) ((J₀ K)^t)
    (markedPower_comap_old K v t)
    (originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere K v t)
    (oldExceptionalPower_atlas K t)

/-- Actual eA for the actual old closed immersion into the same
central fibre, without any separate old-geometry premise. -/
theorem originalCobleDVRSecondExtendingSource_actual_old_iso (t : ℕ) :
    Nonempty ((pullback (x K v)).obj
        ((pullback (z K v)).obj (originalCobleDVRSecondExtendingSource K v t)) ≅
      ((J₀ K)^t).sheaf) := by
  obtain ⟨e,_⟩ := originalCobleDVRFirst_actual_old_J_power_module_comparison K v t
  let M := originalCobleDVRSecondExtendingSource K v t
  exact ⟨(pullbackComp (x K v) (z K v)).app M ≪≫
    originalCobleDVRSecondExtendingSource_old_pullbackComp K v (x K v)
      (originalCobleDVRSecondCentralOldInclusion_over_old K v) t ≪≫ e⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
