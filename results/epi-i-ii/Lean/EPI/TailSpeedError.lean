import EPI.TailRateExact

/-! Bound the two small error terms and establish the open gap and target intervals. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b : ℤ}
variable {z : ℝ}

theorem Data.tiny (h : Data d m a b) (j : chosen d m a b (scale m) z) :
    |Y d m a b / ((a:ℝ)-1) + err d m a b z| < 0.016 := by
  have w : (2290:ℝ)<a := by exact_mod_cast h.a_bounds.1
  have n : 0 < (a:ℝ)-1 := by linarith
  have e := h.table.mass
  have v : |Y d m a b| < 34.3 := by
    rw [caps] at e
    split at e
    · simp only [first] at e; linarith
    · exact e
  have y := h.err_pos j
  have t : |Y d m a b / ((a:ℝ)-1)| < 0.015 := by
    rw [abs_div,abs_of_pos n,div_lt_iff₀ n]
    linarith
  rw [abs_lt] at t ⊢
  constructor <;> linarith

theorem Data.second_order (h : Data d m a b) :
    0 ≤ Z*X m a b^2 / (a:ℝ) ∧ Z*X m a b^2 / (a:ℝ) < 0.24 := by
  have w : (2290:ℝ)<a := by exact_mod_cast h.a_bounds.1
  have n : (0:ℝ)<a := by linarith
  have p : 0 < Z := by linarith [rate_bounds]
  have e := h.table.ratio
  have v : |X m a b| < 36.3 := by
    rw [caps] at e
    split at e
    · simp only [first] at e; linarith
    · exact e
  have s : (X m a b)^2 < 36.3^2 := by rw [← sq_abs];exact pow_lt_pow_left₀ v (abs_nonneg _) (by decide)
  refine ⟨by positivity,(div_lt_iff₀ n).mpr ?_⟩
  linarith only [w,mul_lt_mul_of_pos_left s p,rate_bounds.2]

theorem Data.loss_bounds (h : Data d m a b) (j : chosen d m a b (scale m) z) :
    target d m a b (scale m) - 0.00000001 < Δ d m a b z ∧
      Δ d m a b z < target d m a b (scale m) := by
  have w : (2290:ℝ)<a := by exact_mod_cast h.a_bounds.1
  have n : (0:ℝ)<a := by linarith
  have s := h.err_pos j
  have t := h.loss_exact z
  have e := mul_pos (show 0 < (a:ℝ)-1 by linarith) s.1
  have d := mul_lt_mul_of_pos_left s.2 n
  constructor <;> apply (mul_lt_mul_iff_right₀ n).mp <;> linarith

theorem Data.gap_bounds (h : Data d m a b) (j : chosen d m a b (scale m) z) :
    0.020 < σ a b z ∧ σ a b z < 0.060 := by
  have w : (2290:ℝ)<a := by exact_mod_cast h.a_bounds.1
  have n : (0:ℝ)<a := by linarith
  have e := h.mass_exact z
  have v := ratio_exact (by have := h.a_bounds.1;omega : 0 < a) b m
  have x := mul_lt_mul_of_pos_left gap_constant_bounds.1 n
  have y := mul_lt_mul_of_pos_left gap_constant_bounds.2 n
  have s := h.tiny j
  have u := h.table.gap
  rw [abs_lt] at s u
  unfold σ
  unfold caps at u
  split at u
  · simp only [first] at u
    constructor <;> apply (mul_lt_mul_iff_right₀ n).mp <;> linarith
  next g =>
    simp only [second] at u
    have f := h.scale_long g
    have r := h.a_bounds.2.1
    constructor <;> apply (mul_lt_mul_iff_right₀ n).mp <;> linarith

end
end EPI.Tail
