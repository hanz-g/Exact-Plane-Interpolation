import EPI.PeriodRow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.Polynomial.Monic

/-! A single resonance supplies a monic polynomial for w², hence integrality for both w and its inverse. No number-field degree bound is needed. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
open Polynomial

variable {K : Type*} [Field K] {j A : ℕ} {x : K}

def lower (j A : ℕ) (s : ℤ) : ℤ[X] :=
  1+C s*(C 2*X^j-C (A:ℤ)*((X^2+1)^2*X^(j-2)))

theorem monic (l : 3 ≤ j) (A : ℕ) (s : ℤ) : (X^(2*j) + lower j A s).Monic := by
  apply monic_X_pow_add
  refine lt_of_le_of_lt degree_le_natDegree ?_
  suffices h : (lower j A s).natDegree < 2*j by exact_mod_cast h
  unfold lower
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ((natDegree_C_mul_le _ _).trans_lt ?_))
  · rw [natDegree_one]; omega
  apply (natDegree_sub_le _ _).trans_lt
  refine max_lt ((natDegree_C_mul_le _ _).trans_lt ?_) ((natDegree_C_mul_le _ _).trans_lt ?_)
  · rw [natDegree_X_pow]; omega
  apply natDegree_mul_le.trans_lt
  rw [natDegree_pow,natDegree_X_pow]
  have h := natDegree_add_le (X^2 : ℤ[X]) 1
  rw [natDegree_X_pow,natDegree_one] at h
  omega

theorem clear (p : x ≠ 0) (l : 3 ≤ j) :
    (x+x⁻¹)^2*x^j = (x^2+1)^2*x^(j-2) := by
  have g : (x+x⁻¹)*x = x^2+1 := by rw [add_mul,inv_mul_cancel₀ p,sq]
  calc
    _ = (x+x⁻¹)^2*(x^2*x^(j-2)) := by rw [← pow_add,show 2+(j-2)=j by omega]
    _ = _ := by rw [← mul_assoc,← mul_pow,g]

theorem Test.integral (p : x ≠ 0) (l : 3 ≤ j) (h : Test x x⁻¹ j A) :
    IsIntegral ℤ x := by
  have v : (x⁻¹)^j*x^j = 1 := by rw [← mul_pow,inv_mul_cancel₀ p,one_pow]
  have u := clear p l
  rcases h with h|h
  · refine ⟨_,monic l A 1,?_⟩
    change aeval x (X^(2*j)+lower j A 1) = 0
    simp [lower,map_ofNat]
    rw [pow_mul',sq (x^j)]
    linear_combination x^j*h - v + (A:K)*u
  refine ⟨_,monic l A (-1),?_⟩
  change aeval x (X^(2*j)+lower j A (-1)) = 0
  simp [lower,map_ofNat]
  rw [pow_mul',sq (x^j)]
  linear_combination -x^j*h - v - (A:K)*u

theorem Row.integral (h : Row x j A) (p : x ≠ 0) (l : 3 ≤ j) :
    IsIntegral ℤ x := by
  apply IsIntegral.of_pow (by decide : 0 < (2:ℕ))
  apply Test.integral (pow_ne_zero 2 p) l (A:=A)
  rw [← inv_pow]
  exact h

end
end EPI.Period
