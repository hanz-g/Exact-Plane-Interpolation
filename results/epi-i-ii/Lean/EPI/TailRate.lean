import EPI.TailSize

/-! Exact slope error, bounds on b/a, and control of the displacement to a rational speed. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b : ℤ}

theorem ratio_exact (h : 0 < a) (b m : ℤ) :
    (a:ℝ)*(τ a b-U) = X m a b := by
  have t : (a:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  rw [X,u,v,mul_sub,τ,mul_div_cancel₀ _ t]
  linear_combination -(m:ℝ)*U_eq

theorem Data.τ_bounds (h : Data d m a b) : 2.381 < τ a b ∧ τ a b < 2.402 := by
  have p : (2290:ℝ) < a := by exact_mod_cast h.a_bounds.1
  have n : (0:ℝ) < a := by linarith
  have e := ratio_exact (by have := h.a_bounds.1;omega : 0 < a) b m
  have u := mul_lt_mul_of_pos_left ratio_bounds.1 n
  have v := mul_lt_mul_of_pos_left ratio_bounds.2 n
  have aux : (a:ℝ)*2.381 < a*τ a b ∧ (a:ℝ)*τ a b < a*2.402 := by
    have t := h.table.ratio
    rw [abs_lt,caps] at t
    split at t
    · simp only [first] at t
      constructor <;> linarith
    next k =>
      simp only [second] at t
      have b := h.scale_long k
      constructor <;> linarith [h.a_bounds.2.1]
  exact ⟨(mul_lt_mul_iff_right₀ n).mp aux.1,(mul_lt_mul_iff_right₀ n).mp aux.2⟩

def err (d m a b : ℤ) (z : ℝ) :=
  (a:ℝ)*(τ a b)^2*(z-idealRate d m a b (scale m))

variable {z : ℝ}

theorem Data.err_pos (h : Data d m a b) (j : chosen d m a b (scale m) z) :
    0 < err d m a b z ∧ err d m a b z < 0.000000006 := by
  have p : (2290:ℝ)<a := by exact_mod_cast h.a_bounds.1
  have y : (0:ℝ) < a := by linarith
  have t := h.τ_bounds
  have l : 0 < τ a b := by linarith
  have u := (lt_div_iff₀ y).mp (sub_lt_iff_lt_add'.mpr j.2)
  have g := pow_lt_pow_left₀ t.2 l.le (by decide : 2 ≠ 0)
  rw [err]
  refine ⟨mul_pos (by positivity) (sub_pos.mpr j.1),?_⟩
  linarith only [mul_lt_mul_of_pos_right u (sq_pos_of_pos l),g]

theorem mass_ideal (d m : ℤ) (p : 0 < a) (v : 0 < b) :
    mass a b (idealRate d m a b (scale m)) =
      9 + 2*((e d m:ℝ) - target d m a b (scale m))/((a:ℝ)-1) := by
  have t : 0 < τ a b := by unfold τ;positivity
  exact div_mul_cancel₀ _ (pow_ne_zero 2 t.ne')

theorem error_first (d m a b : ℤ) :
    2*((e d m:ℝ)-target d m a b (scale m)-G*((a:ℝ)-1)) = Y d m a b := by
  unfold Y u η e
  push_cast
  linear_combination -2*(m:ℝ)*G_eq

end
end EPI.Tail
