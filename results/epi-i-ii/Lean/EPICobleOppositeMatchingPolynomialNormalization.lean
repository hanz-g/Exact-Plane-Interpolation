import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Polynomial form of (13.3), avoiding the removable denominator
1+cϑ by homogeneous evaluation. The separate scalar denominator is
the exact manuscript P(-a)^u Φ₀(a)^ϖ, a nonzero field scalar. -/
noncomputable section
namespace EPI.CobleOppositeMatchingPolynomialNormalization
open Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable {K : Type u} [Field K]

def oppositeMatchingNumerator (a c : K) (h : ℕ) (v : Fin (h+1) → K) : K[X] :=
  ∑ i : Fin (h+1), Polynomial.C (v i)*(1+Polynomial.C c*Polynomial.X)^(h-i.val)*
    (Polynomial.C a*(1-Polynomial.C c*Polynomial.X))^i.val

def oppositeMatchingPolynomial (a c m φ : K) (h u w : ℕ) (v : Fin (h+1) → K) : K[X] :=
  Polynomial.C ((m^u*φ^w)⁻¹)*oppositeMatchingNumerator a c h v

theorem oppositeMatchingPolynomial_degree_le (a c m φ : K) (h u w : ℕ)
    (v : Fin (h+1) → K) : (oppositeMatchingPolynomial a c m φ h u w v).natDegree ≤ h := by
  let L := (1 : K[X])+Polynomial.C c*Polynomial.X
  let M := Polynomial.C a*(1-Polynomial.C c*Polynomial.X)
  have hCX : (Polynomial.C c*Polynomial.X).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans (by simp)
  have hOne : (1 : K[X]).natDegree ≤ 1 := by simp
  have hL : L.natDegree ≤ 1 := Polynomial.natDegree_add_le_of_degree_le hOne hCX
  have hM : M.natDegree ≤ 1 := by
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C,zero_add]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hOne hCX)
  have hN : (oppositeMatchingNumerator a c h v).natDegree ≤ h := by
    unfold oppositeMatchingNumerator
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    change (Polynomial.C (v i)*L^(h-i.val)*M^i.val).natDegree ≤ h
    have hA : (Polynomial.C (v i)*L^(h-i.val)).natDegree ≤ h-i.val := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C,zero_add,Polynomial.natDegree_pow]
      exact (Nat.mul_le_mul_left _ hL).trans_eq (mul_one _)
    have hB : (M^i.val).natDegree ≤ i.val := by
      rw [Polynomial.natDegree_pow]
      exact (Nat.mul_le_mul_left _ hM).trans_eq (mul_one _)
    have hi : i.val ≤ h := Nat.lt_succ_iff.mp i.isLt
    exact Polynomial.natDegree_mul_le.trans ((add_le_add hA hB).trans_eq (Nat.sub_add_cancel hi))
  unfold oppositeMatchingPolynomial
  exact Polynomial.natDegree_mul_le.trans (by rwa [Polynomial.natDegree_C,zero_add])

theorem normalized_matching_from_leading (p m φ a c : K) (hp : p ≠ 0) (hm : m ≠ 0) (hφ : φ ≠ 0)
    (h t u w : ℕ) (ht : t+u = 2*h) (v : Fin (h+1) → K) (A : K[X])
    (hEq : Polynomial.C ((p*m)^u)*A =
      Polynomial.C ((p^2)^h)*oppositeMatchingNumerator a c h v) :
    A = Polynomial.C (p^t*φ^w)*oppositeMatchingPolynomial a c m φ h u w v := by
  have hmφ : m^u*φ^w ≠ 0 := mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hφ)
  have hScalar : (p*m)^u*(p^t*φ^w)*(m^u*φ^w)⁻¹ = (p^2)^h := by
    rw [mul_pow,← pow_mul,← ht]
    calc
      _ = (p^(t+u))*((m^u*φ^w)*(m^u*φ^w)⁻¹) := by rw [pow_add]; ring
      _ = _ := by rw [mul_inv_cancel₀ hmφ,mul_one]
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero hp hm)))
  rw [hEq]
  unfold oppositeMatchingPolynomial
  calc
    _ = Polynomial.C ((p^2)^h)*oppositeMatchingNumerator a c h v := rfl
    _ = Polynomial.C (((p*m)^u*(p^t*φ^w))*(m^u*φ^w)⁻¹)*oppositeMatchingNumerator a c h v := by rw [hScalar]
    _ = _ := by rw [map_mul,map_mul]; ring

end EPI.CobleOppositeMatchingPolynomialNormalization
