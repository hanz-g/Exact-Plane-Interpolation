import EPIPaperICriticalOriginalRelativeActualThickCutQuotient
import EPIPaperICriticalProjectiveCoordinatePowerDivisibility
import Mathlib.Algebra.BigOperators.Fin

/-! Construct the actual affine polynomial that lifts a thick chart class
from the finite Laurent wedge. No abstract section-surjectivity input:
each surviving term x^u z^v is lifted by the original centered axes
as axis_a^(u-v) * axis_other^v. -/
namespace EPIPaperI.CriticalOriginalLaurentCompatibleAffineLift
open MvPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalProjectiveCoordinatePowerDivisibility
open scoped BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

def originalLaurentWedgeLift (p : Marks k) (i : Fin 10) (a : Fin 2) (m : ℕ) (P : Plane k) : Plane k :=
  ∑ d ∈ P.support, if d 0 < m then
    C (P.coeff d) * axis p i a ^ (d 0 - d 1) * axis p i (other a) ^ d 1
    else 0

private theorem original_modelBase_wedge_monomial (p : Marks k) (i : Fin 10) (a : Fin 2)
    (d : Fin 2 →₀ ℕ) (c : Base k) (h : d 1 ≤ d 0) :
    modelBasePoly p i a
        (C c * axis p i a ^ (d 0 - d 1) * axis p i (other a) ^ d 1) =
      monomial d c := by
  have hmon : monomial d c = C c * (X (0 : Fin 2) ^ d 0 * X (1 : Fin 2) ^ d 1) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  rw [map_mul, map_mul, modelBasePoly_C, map_pow, map_pow, modelBasePoly_axis,
    ite_eq_left rfl, modelBasePoly_axis, ite_eq_right (other_ne a), mul_pow, hmon]
  rw [mul_assoc, ← mul_assoc (X (0 : Fin 2) ^ (d 0 - d 1)) (X (0 : Fin 2) ^ d 1),
    ← pow_add, Nat.sub_add_cancel h]

theorem original_modelBase_lifts_low_Laurent_wedge (p : Marks k) (i : Fin 10) (a : Fin 2)
    (m : ℕ) (P : Plane k) (h : ∀ d ∈ P.support, d 0 < m → d 1 ≤ d 0) :
    Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ m)
        (modelBasePoly p i a (originalLaurentWedgeLift p i a m P)) =
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ m) P := by
  classical
  let I := (exceptionalModelIdeal k) ^ m
  let f := modelBasePoly p i a
  let q := Ideal.Quotient.mk I
  let s : (Fin 2 →₀ ℕ) → Plane k := fun d =>
    if d 0 < m then C (P.coeff d) * axis p i a ^ (d 0 - d 1) * axis p i (other a) ^ d 1 else 0
  change q (f (∑ d ∈ P.support, s d)) = q P
  calc
    _ = ∑ d ∈ P.support, q (f (s d)) := by rw [map_sum, map_sum]
    _ = ∑ d ∈ P.support, q (monomial d (P.coeff d)) := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases he : d 0 < m
      · change q (f (if d 0 < m then _ else 0)) = _
        rw [ite_eq_left he]
        exact congrArg q (original_modelBase_wedge_monomial p i a d _ (h d hd he))
      · have hz : monomial d (P.coeff d) ∈ I := by
          change monomial d (P.coeff d) ∈ (Ideal.span ({X (0 : Fin 2)} : Set (Plane k))) ^ m
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          refine (coordinate_power_dvd_iff_support (0 : Fin 2) m (monomial d (P.coeff d))).mpr ?_
          intro e he'
          have hed : e = d := Finset.mem_singleton.mp (support_monomial_subset he')
          rw [hed]
          exact Nat.le_of_not_gt he
        change q (f (if d 0 < m then _ else 0)) = _
        rw [ite_eq_right he, map_zero, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hz).symm
    _ = _ := by rw [← map_sum, support_sum_monomial_coeff]

end
end EPIPaperI.CriticalOriginalLaurentCompatibleAffineLift
