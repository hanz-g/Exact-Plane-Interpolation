import EPI.TailWide

/-! Scale and degree bounds, retaining the separate margins of the two rows. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b : ℤ}

theorem shift_a (m a : ℤ) : (a:ℝ) = A*scale m + u m a := by
  rw [u,scale,← mul_assoc,A_eq]
  ring

theorem shift_b (m b : ℤ) : (b:ℝ) = B*scale m + v m b := by
  rw [v,scale,← mul_assoc,B_eq]
  ring

theorem Data.scale_pos (h : Data d m a b) : 539 < scale m := (scale_bound h.large).1

theorem Data.scale_long (h : Data d m a b) (p : ¬ m < 200000) :
    1798 < scale m := (scale_bound h.large).2 (le_of_not_gt p)

theorem Data.a_bounds (h : Data d m a b) :
    2290 < a ∧ 4.252*scale m < a ∧ (a:ℝ) < 4.272*scale m := by
  have q : 0 < scale m := by linarith only [h.scale_pos]
  have s := mul_lt_mul_of_pos_right fastconstant_bounds.1 q
  have t := mul_lt_mul_of_pos_right fastconstant_bounds.2 q
  have i := shift_a m a
  have j := h.table.fast
  have y : (2290:ℝ) < a ∧ 4.252*scale m < a ∧ (a:ℝ) < 4.272*scale m := by
    rw [abs_lt,caps] at j
    split at j
    · simp only [first] at j
      refine ⟨?_,?_,?_⟩ <;> linarith [h.scale_pos]
    next w =>
      simp only [second] at j
      refine ⟨?_,?_,?_⟩ <;> linarith [h.scale_long w]
  exact ⟨by exact_mod_cast y.1,y.2⟩

theorem Data.b_bounds (h : Data d m a b) :
    5400 < b ∧ 10*scale m < b ∧ (b:ℝ) < 10.3*scale m := by
  have q : 0 < scale m := by linarith only [h.scale_pos]
  have s := mul_lt_mul_of_pos_right slowconstant_bounds.1 q
  have t := mul_lt_mul_of_pos_right slowconstant_bounds.2 q
  have i := shift_b m b
  have j := h.table.slow
  have y : (5400:ℝ) < b ∧ 10*scale m < b ∧ (b:ℝ) < 10.3*scale m := by
    rw [abs_lt,caps] at j
    split at j
    · simp only [first] at j
      refine ⟨?_,?_,?_⟩ <;> linarith [h.scale_pos]
    next w =>
      simp only [second] at j
      refine ⟨?_,?_,?_⟩ <;> linarith [h.scale_long w]
  exact ⟨by exact_mod_cast y.1,y.2⟩

theorem Data.slow_degree (h : Data d m a b) :
    2.964*scale m < ts d m a b ∧ (ts d m a b:ℝ) < 3.036*scale m := by
  have x := h.table.slowDegree
  have y : (ts d m a b:ℝ) = 3*(ell d m a:ℝ)-κ d m a b := by exact_mod_cast (degrees ..).1
  rw [abs_lt,caps,w] at x
  split at x
  · simp only [first] at x
    constructor <;> linarith [h.scale_pos]
  next u =>
    simp only [second] at x
    constructor <;> linarith [h.scale_long u]

end
end EPI.Tail
