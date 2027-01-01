import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Field.Basic

/-! Reciprocal parameter readbacks for principal parts on the original
binary rational curve, before transport to its two actual scheme charts. -/
noncomputable section
open scoped Polynomial

namespace EPIOriginalPrincipalParts
universe u v
variable {K : Type u} [Field K] {F : Type v} [Field F]

theorem properFraction_reciprocal (i : K →+* F) (t : F) (ht : t ≠ 0)
    (p q : K[X]) (hp : p.natDegree ≤ q.natDegree) :
    p.eval₂ i t / q.eval₂ i t =
      (p.reflect q.natDegree).eval₂ i t⁻¹ / q.reverse.eval₂ i t⁻¹ := by
  let _ : Invertible t := invertibleOfNonzero ht
  have hp' : (p.reflect q.natDegree).eval₂ i t⁻¹ * t ^ q.natDegree = p.eval₂ i t := by
    simpa only [invOf_eq_inv] using Polynomial.eval₂_reflect_mul_pow i t q.natDegree p hp
  have hq' : q.reverse.eval₂ i t⁻¹ * t ^ q.natDegree = q.eval₂ i t := by
    simpa only [invOf_eq_inv] using Polynomial.eval₂_reverse_mul_pow i t q
  exact (congrArg₂ (fun a b : F => a / b) hp'.symm hq'.symm).trans
    (mul_div_mul_right _ _ (pow_ne_zero q.natDegree ht))

theorem properFraction_reciprocal_values_at_zero (p q : K[X])
    (hp : p.natDegree < q.natDegree) (hq : q.Monic) :
    (p.reflect q.natDegree).eval 0 = 0 ∧ q.reverse.eval 0 = 1 := by
  constructor
  · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hp
  · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse]
    exact hq

theorem reciprocalPole_is_polynomial (i : K →+* F) (t : F) (ht : t ≠ 0)
    (p : K[X]) (m : ℕ) (hp : p.natDegree ≤ m) :
    p.eval₂ i t⁻¹ / (t⁻¹)^m = (p.reflect m).eval₂ i t := by
  let _ : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  have he : (p.reflect m).eval₂ i t * (t⁻¹)^m = p.eval₂ i t⁻¹ := by
    simpa only [invOf_eq_inv, inv_inv] using Polynomial.eval₂_reflect_mul_pow i t⁻¹ m p hp
  exact (div_eq_iff (pow_ne_zero m (inv_ne_zero ht))).2 he.symm

end EPIOriginalPrincipalParts
