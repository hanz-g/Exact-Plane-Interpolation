import EPIPaperICriticalActualRelativeSeparatorWeightedContraction
import Mathlib.RingTheory.Localization.Ideal

/-! The actual separator in the native two-chart polynomial model is
redundant modulo the original exceptional power. It disappears from the
quotient, not from the unweighted Rees chart. -/
namespace EPIPaperI.CriticalOriginalRelativeThickModelSeparatorQuotient
open AlgebraicGeometry MvPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

private theorem modelSeparatorUnitAfterExceptionalQuotient (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (m : ℕ) :
    IsUnit (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ m) (modelSeparator p i a)) := by
  by_cases hm : m = 0
  · rw [hm, pow_zero, Ideal.one_eq_top]
    exact isUnit_of_subsingleton _
  · exact original_model_separator_unit_mod_exceptional_power p hp i a m hm

private theorem modelSeparatorPowersAreUnitsAfterQuotient (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (m : ℕ) :
    Algebra.algebraMapSubmonoid (Plane k ⧸ (exceptionalModelIdeal k) ^ m)
        (Submonoid.powers (modelSeparator p i a)) ≤ IsUnit.submonoid _ := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨b, hb⟩ := (Submonoid.mem_powers_iff y (modelSeparator p i a)).mp hy
  change IsUnit (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ m) y)
  rw [← hb, map_pow]
  exact (modelSeparatorUnitAfterExceptionalQuotient p hp i a m).pow b

def actualRelativeThickModelWithoutSeparator (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (m : ℕ) :
    (Plane k ⧸ (exceptionalModelIdeal k) ^ m) ≃+*
      (Model p i a ⧸ ((exceptionalModelIdeal k) ^ m).map (modelInclusion p i a)) :=
  (IsLocalization.atUnits (Plane k ⧸ (exceptionalModelIdeal k) ^ m)
      (S := Model p i a ⧸ ((exceptionalModelIdeal k) ^ m).map (modelInclusion p i a))
      (Algebra.algebraMapSubmonoid (Plane k ⧸ (exceptionalModelIdeal k) ^ m)
        (Submonoid.powers (modelSeparator p i a)))
      (modelSeparatorPowersAreUnitsAfterQuotient p hp i a m)).toRingEquiv

theorem actualRelativeThickModelWithoutSeparator_mk (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (m : ℕ) (F : Plane k) :
    actualRelativeThickModelWithoutSeparator p hp i a m
        (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ m) F) =
      Ideal.Quotient.mk (((exceptionalModelIdeal k) ^ m).map (modelInclusion p i a))
        (modelInclusion p i a F) := rfl

theorem actualRelativeThickModelWithoutSeparator_inv_mk (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (m : ℕ) (F : Plane k) :
    (actualRelativeThickModelWithoutSeparator p hp i a m).symm
        (Ideal.Quotient.mk (((exceptionalModelIdeal k) ^ m).map (modelInclusion p i a))
          (modelInclusion p i a F)) =
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ m) F := by
  exact (congrArg (actualRelativeThickModelWithoutSeparator p hp i a m).symm
    (actualRelativeThickModelWithoutSeparator_mk p hp i a m F).symm).trans
    ((actualRelativeThickModelWithoutSeparator p hp i a m).symm_apply_apply _)

end
end EPIPaperI.CriticalOriginalRelativeThickModelSeparatorQuotient
