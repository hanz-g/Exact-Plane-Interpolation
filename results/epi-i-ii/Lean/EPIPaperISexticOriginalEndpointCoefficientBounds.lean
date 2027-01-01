import EPIPaperISexticOriginalEndpointSubstitution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.NormNum

/-! On a fixed homogeneous piece, the two actual endpoint restrictions
detect an individual coefficient: after dropping Y₀, its other exponent
is determined by its degree. -/
noncomputable section

namespace EPIPaperISexticProj
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

private theorem endpoint_index_injective {e m : Fin 3 →₀ ℕ} {d : ℕ} {j : Fin 3}
    (hj : j = 1 ∨ j = 2) (he0 : e 0 = 0) (hm0 : m 0 = 0)
    (he : e.degree = d) (hm : m.degree = d) (h : e j = m j) : e = m := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at he hm
  have h12 : e 1 = m 1 ∧ e 2 = m 2 := by
    rcases hj with rfl | rfl
    all_goals constructor <;> omega
  apply Finsupp.ext
  intro k
  rcases ((show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) k) with rfl | rfl | rfl
  · exact he0.trans hm0.symm
  · exact h12.1
  · exact h12.2

private theorem degree_of_homogeneous_support {q : SexticPlanePoly K} {d : ℕ}
    (hq : MvPolynomial.IsHomogeneous q d) {m : Fin 3 →₀ ℕ} (hm : m ∈ q.support) :
    m.degree = d :=
  (Finsupp.degree_apply m).trans (hq.degree_eq_sum_deg_support hm).symm

private theorem endpoint_left_monomial (e : Fin 3 →₀ ℕ) (a : K) :
    MvPolynomial.eval₂Hom Polynomial.C (literalEndpointLeftCoords K) (MvPolynomial.monomial e a) =
      if e 0 = 0 then Polynomial.C (a * 1 ^ e 1) * Polynomial.X ^ e 1 else 0 := by
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  change Polynomial.C a * ((0 : Polynomial K) ^ e 0 * Polynomial.X ^ e 1 * 1 ^ e 2) = _
  by_cases h : e 0 = 0
  · simp [h]
  · simp [h, zero_pow h]

private theorem endpoint_right_monomial (e : Fin 3 →₀ ℕ) (a : K) :
    MvPolynomial.eval₂Hom Polynomial.C (literalEndpointRightCoords K) (MvPolynomial.monomial e a) =
      if e 0 = 0 then Polynomial.C (a * (89 : K) ^ e 2) * Polynomial.X ^ e 2 else 0 := by
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  change Polynomial.C a * ((0 : Polynomial K) ^ e 0 * 1 ^ e 1 *
    (Polynomial.C 89 * Polynomial.X) ^ e 2) = _
  by_cases h : e 0 = 0
  · rw [ite_eq_left h]
    simp only [h, pow_zero, one_pow, one_mul]
    rw [mul_pow, map_mul, map_pow, mul_assoc]
  · simp [h, zero_pow h]

private theorem endpoint_coeff_of_monomial_readback
    (eval : SexticPlanePoly K →+* Polynomial K) (j : Fin 3) (hj : j = 1 ∨ j = 2)
    (w : ℕ → K)
    (heval : ∀ (e : Fin 3 →₀ ℕ) (a : K), eval (MvPolynomial.monomial e a) =
      if e 0 = 0 then Polynomial.C (a * w (e j)) * Polynomial.X ^ e j else 0)
    (q : SexticPlanePoly K) {d : ℕ} (hq : MvPolynomial.IsHomogeneous q d)
    (m : Fin 3 →₀ ℕ) (hm : m ∈ q.support) (hm0 : m 0 = 0) :
    (eval q).coeff (m j) = q.coeff m * w (m j) := by
  classical
  let f (e : Fin 3 →₀ ℕ) := (eval (MvPolynomial.monomial e (q.coeff e))).coeff (m j)
  have hs : (eval q).coeff (m j) = ∑ e ∈ q.support, f e := by
    have h := congrArg (fun a : SexticPlanePoly K => (eval a).coeff (m j)) q.as_sum
    simpa only [map_sum, Polynomial.finsetSum_coeff] using h
  rw [hs, Finset.sum_eq_single m]
  · dsimp [f]
    rw [heval, ite_eq_left hm0, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro e he hem
    dsimp [f]
    rw [heval]
    by_cases he0 : e 0 = 0
    · rw [ite_eq_left he0, Polynomial.coeff_C_mul_X_pow]
      have hn : m j ≠ e j := fun hh => hem
        (endpoint_index_injective hj he0 hm0 (degree_of_homogeneous_support K hq he)
          (degree_of_homogeneous_support K hq hm) hh.symm)
      rw [ite_eq_right hn]
    · rw [ite_eq_right he0, Polynomial.coeff_zero]
  · exact fun hn => (hn hm).elim

theorem literalSextic_endpointLeft_coeff
    (q : SexticPlanePoly K) {d : ℕ} (hq : MvPolynomial.IsHomogeneous q d)
    (m : Fin 3 →₀ ℕ) (hm : m ∈ q.support) (hm0 : m 0 = 0) :
    (MvPolynomial.eval₂Hom Polynomial.C (literalEndpointLeftCoords K) q).coeff (m 1) =
      q.coeff m := by
  simpa only [one_pow, mul_one] using
    endpoint_coeff_of_monomial_readback K _ 1 (Or.inl rfl) (fun n => 1 ^ n)
      (endpoint_left_monomial K) q hq m hm hm0

theorem literalSextic_endpointRight_coeff
    (q : SexticPlanePoly K) {d : ℕ} (hq : MvPolynomial.IsHomogeneous q d)
    (m : Fin 3 →₀ ℕ) (hm : m ∈ q.support) (hm0 : m 0 = 0) :
    (MvPolynomial.eval₂Hom Polynomial.C (literalEndpointRightCoords K) q).coeff (m 2) =
      q.coeff m * (89 : K) ^ m 2 :=
  endpoint_coeff_of_monomial_readback K _ 2 (Or.inr rfl) (fun n => 89 ^ n)
    (endpoint_right_monomial K) q hq m hm hm0

theorem literalSextic_endpoint_support_bounds [CharZero K]
    (q : SexticPlanePoly K) {d : ℕ} (hq : MvPolynomial.IsHomogeneous q d)
    (hqJ : q ∈ literalSexticProjectiveIdeal K)
    (m : Fin 3 →₀ ℕ) (hm : m ∈ q.support) (hm0 : m 0 = 0) :
    2 ≤ m 1 ∧ 4 ≤ m 2 := by
  have hn := MvPolynomial.mem_support_iff.mp hm
  constructor
  · apply Nat.le_of_not_gt
    intro hb
    have h := Polynomial.X_pow_dvd_iff.mp (literalSextic_endpointLeft_divisibility K q hqJ) _ hb
    rw [literalSextic_endpointLeft_coeff K q hq m hm hm0] at h
    exact hn h
  · apply Nat.le_of_not_gt
    intro hb
    have h := Polynomial.X_pow_dvd_iff.mp (literalSextic_endpointRight_divisibility K q hqJ) _ hb
    rw [literalSextic_endpointRight_coeff K q hq m hm hm0] at h
    exact hn ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (by norm_num)))

end EPIPaperISexticProj
