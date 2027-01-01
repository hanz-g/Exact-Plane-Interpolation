import EPIPaperISexticOriginalCobleDVRSecondExtendingHomSeparated
import EPIPaperISexticOriginalCobleDVRSecondExtendingHomScalarComparison
import EPIPowerSeriesFiniteFromResidue
import Mathlib.LinearAlgebra.FreeModule.PID

/-! The genuine extending sections are a finite free DVR module
whenever the native Hom on the actual W is finite dimensional.
This statement does not compute the dimension of that Hom. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev H (d t : ℕ) := A K v t ⟶ B K v d
private abbrev HW (d t : ℕ) := (AW K v).obj (A K v t) ⟶ (AW K v).obj (B K v d)

theorem originalCoble_extending_Hom_finite_of_actual_W_finite (d t : ℕ)
    (hW : letI := originalCobleExtensionWHomModule K v d t
      FiniteDimensional K (HW K v d t)) :
    letI := originalCobleExtendingHomDVRModule K v d (d/6) t
    Module.Finite (PowerSeries K) (H K v d t) := by
  let _ := originalCobleExtensionWHomModule K v d t
  let _ := originalCobleExtensionHomModule K v d t
  let _ := originalCobleExtendingHomDVRModule K v d (d/6) t
  exact EPI.PowerSeriesSeparatedNakayama.finite_of_injective_mod_X_quotient_of_separated
    (originalCobleExtensionHomTauLinear K v d t)
    (originalCoble_extending_Hom_const_scalar K v d t)
    (originalCoble_extending_Hom_X_scalar K v d t)
    (originalCobleExtensionHomWQuotientLinear K v d t)
    (originalCobleExtensionHomWQuotientLinear_injective K v d t) hW
    (originalCoble_extending_Hom_tau_adic_separated K v d (d/6) t)

theorem originalCoble_extending_Hom_finite_free_of_actual_W_finite (d t : ℕ)
    (hW : letI := originalCobleExtensionWHomModule K v d t
      FiniteDimensional K (HW K v d t)) :
    letI := originalCobleExtendingHomDVRModule K v d (d/6) t
    Module.Finite (PowerSeries K) (H K v d t) ∧ Module.Free (PowerSeries K) (H K v d t) := by
  let _ := originalCobleExtendingHomDVRModule K v d (d/6) t
  let hF : Module.Finite (PowerSeries K) (H K v d t) :=
    originalCoble_extending_Hom_finite_of_actual_W_finite K v d t hW
  let _ : Module.Finite (PowerSeries K) (H K v d t) := hF
  let _ : Module.IsTorsionFree (PowerSeries K) (H K v d t) :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr (by
      intro r a ha
      by_cases hr : r = 0
      · exact Or.inl hr
      · have hh : r • a = r • (0 : H K v d t) := ha.trans (smul_zero r).symm
        exact Or.inr
          (originalCoble_extending_Hom_nonzero_DVR_scalar_injective K v d (d/6) t r hr hh))
  exact ⟨hF,inferInstance⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
