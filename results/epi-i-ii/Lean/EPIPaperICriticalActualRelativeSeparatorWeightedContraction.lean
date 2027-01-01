import EPIPaperICriticalRelativeReesCutToModel
import EPIPaperICriticalActualRelativeReesCutWeightedIdeal
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Localization.Ideal

/-! Contract the exact marked full-DVR exceptional power through the
original separator localization. The separator is already a unit modulo
every positive exceptional power, not because t or any exceptional
coordinate is inverted. This is not the final Hasse coefficient argument. -/

namespace EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction

open MvPolynomial
open EPIOneMarkedRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalRelativeReesCutToModel
open EPIPaperI.CriticalActualRelativeReesCutWeightedIdeal
open scoped BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev exceptionalModelIdeal (k : Type u) [Field k] : Ideal (Plane k) :=
  Ideal.span ({X (0 : Fin 2)} : Set (Plane k))

theorem actual_model_base_mod_exceptional (p : Marks k) (i : Fin 10) (a : Fin 2) :
    (Ideal.Quotient.mk (exceptionalModelIdeal k)).comp (modelBasePoly p i a) =
      (((Ideal.Quotient.mk (exceptionalModelIdeal k)).comp MvPolynomial.C).comp
        (MvPolynomial.eval (markCoordinate (p i)))) := by
  let e := Ideal.Quotient.mk (exceptionalModelIdeal k)
  have hx : e (X (0 : Fin 2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  apply MvPolynomial.ringHom_ext
  · intro r
    change e (modelBasePoly p i a (C r)) = e (C (MvPolynomial.eval (markCoordinate (p i)) (C r)))
    rw [modelBasePoly_C, MvPolynomial.eval_C]
  · intro d
    change e (modelBasePoly p i a (X d)) =
      e (C (MvPolynomial.eval (markCoordinate (p i)) (X d)))
    rw [MvPolynomial.eval_X]
    have h := congrArg e (modelBasePoly_axis p i a d)
    rw [axis, map_sub, modelBasePoly_C, map_sub] at h
    have hz : e (if d = a then X 0 else X 0 * X 1 : Plane k) = 0 := by
      by_cases hda : d = a
      · rw [ite_eq_left hda, hx]
      · rw [ite_eq_right hda, map_mul, hx, zero_mul]
    exact sub_eq_zero.mp (h.trans hz)

theorem original_model_separator_unit_mod_exceptional_power (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2)
    (n : ℕ) (hn : n ≠ 0) :
    IsUnit (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n) (modelSeparator p i a)) := by
  have he := DFunLike.congr_fun (actual_model_base_mod_exceptional p i a) (separator p i)
  change Ideal.Quotient.mk (exceptionalModelIdeal k) (modelSeparator p i a) =
    Ideal.Quotient.mk (exceptionalModelIdeal k) (C (MvPolynomial.eval (markCoordinate (p i)) (separator p i))) at he
  have hb : IsUnit (MvPolynomial.eval (markCoordinate (p i)) (separator p i)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (separator_residue_at_mark_ne p hp i))
  exact (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk (exceptionalModelIdeal k) hn).mpr
    (he.symm ▸ (hb.map (MvPolynomial.C : Base k →+* Plane k)).map
      (Ideal.Quotient.mk (exceptionalModelIdeal k)))

theorem original_model_exceptional_power_mem_iff_before_separator (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (n : ℕ)
    (P : Plane k) :
    modelInclusion p i a P ∈ ((exceptionalModelIdeal k) ^ n).map (modelInclusion p i a) ↔
      P ∈ (exceptionalModelIdeal k) ^ n := by
  constructor
  · intro h
    by_cases hn : n = 0
    · simpa only [hn, pow_zero, Ideal.one_eq_top] using
        (show P ∈ (⊤ : Ideal (Plane k)) from trivial)
    let J := (exceptionalModelIdeal k) ^ n
    let q := Ideal.Quotient.mk J
    have hunit : IsUnit (q (modelSeparator p i a)) :=
      original_model_separator_unit_mod_exceptional_power p hp i a n hn
    obtain ⟨s, hs, hmul⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (modelSeparator p i a)) (Model p i a) J P).mp h
    obtain ⟨r, hr⟩ := (Submonoid.mem_powers_iff s (modelSeparator p i a)).mp hs
    have hsu : IsUnit (q s) := by
      rw [← hr, map_pow]
      exact hunit.pow r
    have hz : q (s * P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmul
    rw [map_mul] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (hsu.mul_left_cancel (hz.trans (mul_zero (q s)).symm))
  · exact Ideal.mem_map_of_mem _

theorem original_cut_weighted_membership_implies_exact_unlocalized_exceptional_power
    (p : Marks k) (hp : Function.Injective (centralMarks p)) (i : Fin 10)
    (a : Fin 2) (n : Fin 10 → ℕ) (F : Plane k)
    (h : cutCoeff p i a F ∈ (∏ j : Fin 10, (mark p j) ^ n j).map (cutCoeff p i a)) :
    modelBasePoly p i a F ∈ (exceptionalModelIdeal k) ^ n i := by
  rw [original_cut_weighted_product_principal p i a n] at h
  have hmap := Ideal.mem_map_of_mem (cutToModel p hp i a) h
  rw [Ideal.map_span, Set.image_singleton, map_pow, cutToModel_base, cutToModel_base,
    modelBase_axis_image, ite_eq_left rfl] at hmap
  apply (original_model_exceptional_power_mem_iff_before_separator p hp i a (n i)
    (modelBasePoly p i a F)).mp
  rw [Ideal.map_pow, exceptionalModelIdeal, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_pow]
  exact hmap

end
end EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
