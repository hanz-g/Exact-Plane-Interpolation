import EPIPaperICriticalActualRelativeSeparatorWeightedContraction
import EPIPaperICriticalOriginalRelativeExceptionalPowerToHasse
import Mathlib.RingTheory.Coprime.Lemmas

/-! Every genuine full-DVR marked cut reads one exact power of its own
labelled mark. Combining all labels is a base-ring statement, not
a claim that the square-zero fibre has the same extending kernels. -/
namespace EPIPaperI.CriticalOriginalRelativeNativeCutMarkedPower
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesCutWeightedIdeal
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalOriginalRelativeExceptionalPowerToHasse
open scoped BigOperators

set_option autoImplicit false
variable {k : Type*} [Field k]

theorem original_cut_weighted_polynomial_iff_own_mark_power (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2)
    (n : Fin 10 → ℕ) (F : Plane k) :
    cutCoeff p i a F ∈ (∏ j : Fin 10, (mark p j) ^ n j).map (cutCoeff p i a) ↔
      F ∈ (mark p i) ^ n i := by
  constructor
  · intro h
    exact original_model_exceptional_power_forces_same_mark_power p i a (n i) F
      (original_cut_weighted_membership_implies_exact_unlocalized_exceptional_power p hp i a n F h)
  · intro h
    have hm := Ideal.mem_map_of_mem (cutCoeff p i a) h
    rw [Ideal.map_pow, original_cut_own_mark_principal, Ideal.span_singleton_pow] at hm
    rw [original_cut_weighted_product_principal]
    exact hm

theorem original_weighted_product_mem_iff_all_same_mark_powers (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (F : Plane k) :
    F ∈ ∏ j : Fin 10, (mark p j) ^ n j ↔ ∀ j : Fin 10, F ∈ (mark p j) ^ n j := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp
  · intro i _ j _ hij
    exact (marked_pairwise_coprime p hp hij).pow

end EPIPaperI.CriticalOriginalRelativeNativeCutMarkedPower
