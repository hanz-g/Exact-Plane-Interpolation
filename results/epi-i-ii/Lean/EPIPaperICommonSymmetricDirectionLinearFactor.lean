import EPIPaperICommonSymmetricDirectionCosts

/-! The two factors use different estimates. The distinguished factor needs d-fold vanishing and the other factor uses one reserved slot -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Polynomial
variable {A : Type u} [CommRing A] {J : Ideal A} {u₀ : ℕ → ℕ}
variable {k m d : ℕ} {p : A[X]}


theorem costs.keep (a : costs J u₀ k p) (s : ∀ i, u₀ (i+1) ≤ u₀ i + d)
    (x : A) {r : A} (hr : r ∈ J ^ d) :
    costs J u₀ k ((C x + X * C r) * p) := by
  rw [add_mul,mul_assoc]
  exact (a.left x).add (a.high s hr)

theorem costs.spend (a : costs J u₀ (k+1) p) (s : Monotone u₀) (x r : A) :
    costs J u₀ k ((C x + X * C r) * p) := by
  rw [add_mul,mul_assoc]
  have m : costs J u₀ k p := fun i =>
    (Ideal.pow_le_pow_right (s (Nat.add_le_add_left (Nat.le_succ _) i))) (a i)
  refine (m.left x).add ?_
  rintro (_|i)
  · rw [coeff_X_mul_zero]
    exact Ideal.zero_mem _
  rw [coeff_X_mul,Nat.succ_add]
  exact (a.left r) i

theorem costs.keep_many (a : costs J u₀ k p) (s : ∀ i, u₀ (i+1) ≤ u₀ i + d)
    (x : A) {r : A} (hr : r ∈ J ^ d) (m : ℕ) :
    costs J u₀ k ((C x + X * C r)^m * p) := by
  induction m with
  | zero => rwa [pow_zero,one_mul]
  | succ m ih => rw [pow_succ',mul_assoc]; exact ih.keep s x hr

theorem costs.spend_all (a : costs J u₀ k p) (s : Monotone u₀) (x r : A) :
    costs J u₀ 0 ((C x + X * C r)^k * p) := by
  induction k generalizing p with
  | zero => rwa [pow_zero,one_mul]
  | succ k ih => rw [pow_succ,mul_assoc]; exact ih (a.spend s x r)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
