import EPICobleBivariatePolynomialCoefficientTable

/-! Reconstruct the opposite polynomial on the very same two affine
variables from its ordinary degree-h binary coefficients in K[z].
The actual finite degree-p bound guarantees exact recovery, not a
choice of a polynomial representing a rational function. -/
noncomputable section
namespace EPI.CobleBivariatePolynomialCoefficientTable
open Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

def bivariateInnerFromBase (h : ℕ) (a : Fin (h+1) → K[X]) (k : ℕ) : K[X] :=
  ∑ j : Fin (h+1), Polynomial.C ((a j).coeff k)*Polynomial.X^(h-j.val)

def bivariateFromBase (h p : ℕ) (a : Fin (h+1) → K[X]) : (K[X])[X] :=
  ∑ k ∈ Finset.range (p+1), Polynomial.C (bivariateInnerFromBase K h a k)*Polynomial.X^k

theorem bivariateInnerFromBase_natDegree_le (h : ℕ) (a : Fin (h+1) → K[X]) (k : ℕ) :
    (bivariateInnerFromBase K h a k).natDegree ≤ h := by
  unfold bivariateInnerFromBase
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem bivariateInnerFromBase_coeff (h : ℕ) (a : Fin (h+1) → K[X]) (k : ℕ) (j : Fin (h+1)) :
    (bivariateInnerFromBase K h a k).coeff (h-j.val) = (a j).coeff k := by
  classical
  unfold bivariateInnerFromBase
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_left rfl,mul_one]
  · intro i _ hi
    have hne : h-i.val ≠ h-j.val := by
      intro he
      apply hi
      apply Fin.ext
      have hi' : i.val ≤ h := Nat.lt_succ_iff.mp i.isLt
      have hj' : j.val ≤ h := Nat.lt_succ_iff.mp j.isLt
      omega
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right hne.symm,mul_zero]

theorem bivariateFromBase_natDegree_le (h p : ℕ) (a : Fin (h+1) → K[X]) :
    (bivariateFromBase K h p a).natDegree ≤ p := by
  unfold bivariateFromBase
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by
    have := Finset.mem_range.mp hk
    omega)

theorem bivariateFromBase_coeff (h p : ℕ) (a : Fin (h+1) → K[X]) (k : ℕ) (hk : k ≤ p) :
    (bivariateFromBase K h p a).coeff k = bivariateInnerFromBase K h a k := by
  unfold bivariateFromBase
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_left rfl,mul_one]
  · intro i _ hi
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right hi.symm,mul_zero]

theorem bivariateFromBase_inner_degree_le (h p : ℕ) (a : Fin (h+1) → K[X]) (k : ℕ) :
    ((bivariateFromBase K h p a).coeff k).natDegree ≤ h := by
  by_cases hk : k ≤ p
  · rw [bivariateFromBase_coeff K h p a k hk]
    exact bivariateInnerFromBase_natDegree_le K h a k
  · have hD := (bivariateFromBase_natDegree_le K h p a).trans_lt (Nat.lt_of_not_ge hk)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hD,Polynomial.natDegree_zero]
    exact Nat.zero_le _

theorem bivariateFromBase_exact_coefficient (h p : ℕ) (a : Fin (h+1) → K[X])
    (ha : ∀ j, (a j).natDegree ≤ p) (j : Fin (h+1)) :
    bivariateBaseCoefficient K (bivariateFromBase K h p a) p (h-j.val) = a j := by
  unfold bivariateBaseCoefficient
  calc
    _ = ∑ k ∈ Finset.range (p+1), Polynomial.C ((a j).coeff k)*Polynomial.X^k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ p := by have := Finset.mem_range.mp hk; omega
      rw [bivariateFromBase_coeff K h p a k hk',bivariateInnerFromBase_coeff K h a k j]
    _ = _ := (Polynomial.as_sum_range_C_mul_X_pow' (a j) (by
      have := ha j
      omega : (a j).natDegree < p+1)).symm

end EPI.CobleBivariatePolynomialCoefficientTable
