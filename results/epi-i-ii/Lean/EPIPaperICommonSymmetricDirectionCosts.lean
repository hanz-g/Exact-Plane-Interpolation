import EPIPaperICommonSymmetricFlag
import Mathlib.Algebra.Polynomial.Coeff

/-! Jet profiles with step at most d. Reserve k factors of unknown quotient degree -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Polynomial
variable {A : Type u} [CommRing A] {J : Ideal A} {u₀ : ℕ → ℕ}
variable {k m d : ℕ} {p : A[X]}


def costs (J : Ideal A) (u₀ : ℕ → ℕ) (k : ℕ) (p : A[X]) : Prop :=
  ∀ i, p.coeff i ∈ J ^ u₀ (i+k)

theorem costs.add {q : A[X]} (a : costs J u₀ k p) (b : costs J u₀ k q) :
    costs J u₀ k (p+q) := by
  intro i
  rw [coeff_add]
  exact Ideal.add_mem _ (a i) (b i)

theorem costs.left (a : costs J u₀ k p) (r : A) :
    costs J u₀ k (C r*p) := by
  intro i
  rw [coeff_C_mul]
  exact Ideal.mul_mem_left _ r (a i)

theorem costs.start {r : A} (w : r ∈ J ^ u₀ k) : costs J u₀ k (C r) := by
  intro i
  cases i with
  | zero => simpa only [coeff_C_zero,zero_add] using w
  | succ i => rw [coeff_C,ite_eq_right (Nat.succ_ne_zero _)]; exact Ideal.zero_mem _

theorem costs.high (a : costs J u₀ k p)
    (s : ∀ i, u₀ (i+1) ≤ u₀ i + d) {r : A} (hr : r ∈ J^d) :
    costs J u₀ k (X*(C r*p)) := by
  rintro (_|i)
  · rw [coeff_X_mul_zero]
    exact Ideal.zero_mem _
  rw [coeff_X_mul,coeff_C_mul,Nat.succ_add]
  apply Ideal.pow_le_pow_right (s (i+k))
  rw [pow_add,mul_comm]
  exact Ideal.mul_mem_mul hr (a i)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
