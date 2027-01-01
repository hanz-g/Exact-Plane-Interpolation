import EPIPaperIActualTwistedSpecialNodeBranches
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Flat.TorsionFree

/-! The actual smoothing parameter of the regular completed twisted
chart. The structural homomorphism is the native substitution π=xw.
Flatness is over the actual DVR K[[π]], not over a replacement field. -/
namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
open Finsupp

variable (K : Type*) [Field K]

private theorem nodeIndex_first : nodeIndex 0 = 1 := by
  simp [nodeIndex]

theorem parameter_hasSubst : PowerSeries.HasSubst (parameter K) := by
  rw [parameter_monomial]
  apply PowerSeries.HasSubst.monomial
  intro h
  have hz := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  simp only [nodeIndex_first, Finsupp.zero_apply, Nat.one_ne_zero] at hz

def parameterMap : PowerSeries K →ₐ[K] CompletedChart K :=
  PowerSeries.substAlgHom (parameter_hasSubst K)

theorem parameterMap_X :
    parameterMap K (PowerSeries.X : PowerSeries K) =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 :=
  PowerSeries.substAlgHom_X (parameter_hasSubst K)

theorem parameterMap_diagonal_coeff (f : PowerSeries K) (n : ℕ) :
    MvPowerSeries.coeff (n • nodeIndex) (parameterMap K f) =
      PowerSeries.coeff n f := by
  classical
  have hp (k : ℕ) :
      (parameter K)^k = MvPowerSeries.monomial (k • nodeIndex) (1 : K) := by
    rw [parameter_monomial, MvPowerSeries.monomial_pow, one_pow]
  change MvPowerSeries.coeff (n • nodeIndex)
      (PowerSeries.substAlgHom (parameter_hasSubst K) f) = _
  rw [PowerSeries.coe_substAlgHom, PowerSeries.coeff_subst (parameter_hasSubst K)]
  rw [finsum_eq_single _ n]
  · rw [hp, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
  · intro k hk
    have hne : n • nodeIndex ≠ k • nodeIndex := by
      intro hEq
      apply hk
      have e := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hEq
      simpa only [Finsupp.nsmul_apply, nodeIndex_first, nsmul_eq_mul, Nat.cast_id, mul_one] using e.symm
    rw [hp, MvPowerSeries.coeff_monomial_ne hne, smul_zero]

theorem parameterMap_injective : Function.Injective (parameterMap K) := by
  intro f g h
  apply PowerSeries.ext
  intro n
  exact (parameterMap_diagonal_coeff K f n).symm.trans
    ((congrArg (fun q : CompletedChart K =>
      MvPowerSeries.coeff (n • nodeIndex) q) h).trans
      (parameterMap_diagonal_coeff K g n))

theorem regular_chart_flat :
    letI : Algebra (PowerSeries K) (CompletedChart K) :=
      (parameterMap K).toRingHom.toAlgebra
    Module.Flat (PowerSeries K) (CompletedChart K) := by
  let : Algebra (PowerSeries K) (CompletedChart K) :=
    (parameterMap K).toRingHom.toAlgebra
  have hi : Function.Injective (algebraMap (PowerSeries K) (CompletedChart K)) :=
    parameterMap_injective K
  have h : Module.IsTorsionFree (PowerSeries K) (CompletedChart K) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro a f hz
    rw [Algebra.smul_def] at hz
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hz with h0 | h0
    · exact Or.inl (hi (h0.trans (map_zero _).symm))
    · exact Or.inr h0
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
  exact Submodule.isTorsionFree_iff_torsion_eq_bot.mp h

end
end EPI.Incidence.Coble.TwistedNode
