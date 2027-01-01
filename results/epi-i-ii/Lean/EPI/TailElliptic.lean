import EPI.TailSpeed

/-! The single and separated-pair numerical hypotheses of I, §10 on the elliptic test. No period vanishing is assumed here. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b : ℤ}

def Span (d m b : ℤ) := ∀ n : ℤ, n = b-1 ∨ n = b →
  3 ≤ linearJ d m n ∧ linearJ d m n ≤ 10*n ∧ n ≤ 10*linearJ d m n

def ShortSpan (d m b : ℤ) := ∀ n : ℤ, n = b-1 ∨ n = b →
  3 ≤ linearJ d m n ∧ linearJ d m n ≤ 17000 ∧ n ≤ 10*linearJ d m n

theorem Data.near_power (h : Data d m a b) {n : ℤ} (e : n = b-1 ∨ n = b) :
    |(n:ℝ)-β*m| < 28 := by
  have i := h.table.slow
  rw [v,abs_lt,caps] at i
  have t : (b:ℝ)-1 ≤ n ∧ (n:ℝ) ≤ b := by
    exact_mod_cast (show b-1 ≤ n ∧ n ≤ b by omega)
  rw [abs_lt]
  split at i
  · simp only [first] at i;constructor <;> linarith
  · simp only [second] at i;constructor <;> linarith

theorem Data.exponent (h : Data d m a b) {n : ℤ} (e : n = b-1 ∨ n = b) :
    |(linearJ d m n:ℝ)-(73-23*r-2*β)*m| < 60 := by
  have f := abs_lt.mp (h.near_power e)
  have u := h.affine
  unfold η at u
  unfold linearJ
  push_cast
  rw [abs_lt]
  constructor <;> linarith only [f,u.1,u.2.1]

theorem Data.intervals (h : Data d m a b) {n : ℤ} (e : n = b-1 ∨ n = b) :
    0.09162*(m:ℝ)-28 < n ∧ (n:ℝ) < 0.09163*m+28 ∧
    0.08435*(m:ℝ)-60 < linearJ d m n ∧ (linearJ d m n:ℝ) < 0.08436*m+60 := by
  have c : (0:ℝ)<m := by exact_mod_cast h.strip.2.1
  have f := abs_lt.mp (h.near_power e)
  have g := abs_lt.mp (h.exponent e)
  exact ⟨by linarith [mul_lt_mul_of_pos_right beta_bounds.1 c],
    by linarith [mul_lt_mul_of_pos_right beta_bounds.2 c],
    by linarith [mul_lt_mul_of_pos_right exponent_bounds.1 c],
    by linarith [mul_lt_mul_of_pos_right exponent_bounds.2 c]⟩

theorem Data.span (h : Data d m a b) : Span d m b := by
  intro n e
  have t := h.intervals e
  have s : (60000:ℝ)≤m := by exact_mod_cast h.large
  have u : 3 ≤ (linearJ d m n:ℝ) ∧ (linearJ d m n:ℝ) ≤ 10*n ∧
      (n:ℝ) ≤ 10*linearJ d m n := by
    refine ⟨?_,?_,?_⟩ <;> linarith
  exact_mod_cast u

theorem Data.short_span (h : Data d m a b) (j : m < 200000) : ShortSpan d m b := by
  intro n e
  have t := h.intervals e
  have s : (m:ℝ) < 200000 := by exact_mod_cast j
  have u : (linearJ d m n:ℝ) ≤ 17000 := by linarith
  exact ⟨(h.span n e).1,by exact_mod_cast u,(h.span n e).2.2⟩

end
end EPI.Tail
