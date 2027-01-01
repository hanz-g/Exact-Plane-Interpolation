import EPI.MomentPrefix

/-! Triangular change of Taylor coordinates. Lower moments of a scalar vector vanish in either orientation simultaneously. The proof uses a single binomial recurrence. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

variable {K : Type*} [Field K] [CharZero K] {a n k j : ℕ}

theorem binomial_step (K : Type*) [Field K] (m j : ℕ) :
    (m.choose (j+1):K)*(j+1) = (m.choose j:K)*((m:K)-j) := by
  rcases le_or_gt j m with g|g
  · have e := congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq m j)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub g] using e
  · rw [Nat.choose_eq_zero_of_lt g,Nat.choose_eq_zero_of_lt (show m < j+1 by omega)]
    simp

def functional (a : ℕ) (s : ℕ → ℕ) (x : ℕ → K) (j : ℕ) :=
  ∑ i ∈ range a, ((s i).choose j:K)*x i

theorem reflect (x : ℕ → K) {s t : ℕ → ℕ}
    (v : ∀ i, i < a → s i + t i = n)
    (h : ∀ j, j ≤ k → functional a s x j = 0) :
    functional a t x k = 0 := by
  induction k generalizing x with
  | zero => simpa [functional] using h 0 le_rfl
  | succ k ih =>
    let y := fun i => ((t i:K)-k) * x i
    have u (j : ℕ) (g : j ≤ k) : functional a s y j = 0 := by
      calc
        _ = (n-j-k:K)*functional a s x j-(j+1:K)*functional a s x (j+1) := by
          unfold functional
          rw [mul_sum,mul_sum,← sum_sub_distrib]
          apply sum_congr rfl
          intro i b
          have w : (s i:K)+t i = n := by exact_mod_cast v i (mem_range.mp b)
          dsimp only [y]
          rw [← w]
          linear_combination x i * binomial_step K (s i) j
        _ = 0 := by rw [h _ (by omega),h _ (by omega)]; ring
    apply mul_left_cancel₀ (show (k:K)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
    rw [mul_zero,← ih y u]
    unfold functional
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by
      dsimp only [y]
      linear_combination x i * binomial_step K (t i) k

end
end EPI.Moment
