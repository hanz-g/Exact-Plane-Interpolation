import EPIPaperICriticalActualRelativeTenMarkCenter
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual mark-i separator does not vanish anywhere on the same mark-i section over k[[t]],
proved in its actual quotient ring. This is the base-open coverage input, not a Proj cover. -/
namespace EPIPaperI.CriticalActualRelativeSeparatorMarkUnit
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIOneMarkedRees MvPolynomial
open scoped BigOperators
variable {k : Type*} [Field k]

theorem separator_quotient_equals_original_mark_value (p : Marks k) (i : Fin 10) :
    Ideal.Quotient.mk (mark p i) (separator p i) =
      Ideal.Quotient.mk (mark p i)
        (C ((MvPolynomial.eval (markCoordinate (p i))) (separator p i))) := by
  let Q := Plane k ⧸ mark p i
  let f : Plane k →+* Q := Ideal.Quotient.mk (mark p i)
  let ev := MvPolynomial.eval (markCoordinate (p i))
  have hx (a : Fin 2) : f (X a) = f (C (markCoordinate (p i) a)) := by
    have ha : f (axis p i a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (axis_mem_mark p i a)
    rw [axis, map_sub] at ha
    exact sub_eq_zero.mp ha
  change f (separator p i) = f (C (ev (separator p i)))
  rw [separator, map_prod, map_prod ev, map_prod (C : Base k →+* Plane k), map_prod]
  apply Finset.prod_congr rfl
  intro l _
  let a := differenceAxis p i l
  change f (axis p l a) = f (C (ev (axis p l a)))
  rw [axis, map_sub f, map_sub ev, MvPolynomial.eval_X, MvPolynomial.eval_C,
    map_sub (C : Base k →+* Plane k), map_sub f, hx]

theorem original_separator_unit_mod_own_mark (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) :
    IsUnit (Ideal.Quotient.mk (mark p i) (separator p i)) := by
  rw [separator_quotient_equals_original_mark_value]
  have h : IsUnit ((MvPolynomial.eval (markCoordinate (p i))) (separator p i)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (separator_residue_at_mark_ne p hp i))
  exact h.map ((Ideal.Quotient.mk (mark p i)).comp (C : Base k →+* Plane k))

theorem original_separator_not_mem_prime_over_own_mark (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10)
    (P : Ideal (Plane k)) [P.IsPrime] (hi : mark p i ≤ P) :
    separator p i ∉ P := by
  intro hz
  have h := (original_separator_unit_mod_own_mark p hp i).map (Ideal.Quotient.factor hi)
  change IsUnit (Ideal.Quotient.mk P (separator p i)) at h
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz] at h
  exact not_isUnit_zero h

end EPIPaperI.CriticalActualRelativeSeparatorMarkUnit
