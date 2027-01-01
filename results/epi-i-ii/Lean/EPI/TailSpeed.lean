import EPI.TailSpeedError
import EPI.TailDeficits

/-! Construct a rational speed of the required reduced denominator. All inequalities of (11.2) and (11.3) follow. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b : ℤ}
variable {z : ℝ}

theorem Data.rate_bounds (h : Data d m a b) (j : chosen d m a b (scale m) z) :
    0.4063 < z ∧ z < 0.41624 := by
  have w : (2290:ℝ)<a := by exact_mod_cast h.a_bounds.1
  have n : (0:ℝ)<a := by linarith
  have k := pow_lt_pow_left₀ h.τ_bounds.1 (by norm_num) (by decide : 2 ≠ 0)
  let F := (a:ℝ)*τ a b^2
  have q : (a:ℝ)*2.381^2 < F := mul_lt_mul_of_pos_left k n
  have p : 0 < F := by linarith
  have i := mul_lt_mul_of_pos_left EPI.Tail.rate_bounds.1 p
  have u := mul_lt_mul_of_pos_left EPI.Tail.rate_bounds.2 p
  have g : F*(z-Z) = _ := h.rate_exact z
  have b := h.tiny j
  have e := h.table.rate
  have v := h.second_order
  rw [abs_lt] at b e
  unfold caps at e
  split at e
  · simp only [first] at e
    constructor <;> apply (mul_lt_mul_iff_right₀ p).mp <;> linarith
  next s =>
    simp only [second] at e
    have d := h.scale_long s
    have z0 := h.a_bounds.2.1
    constructor <;> apply (mul_lt_mul_iff_right₀ p).mp <;> linarith

theorem Data.speed (h : Data d m a b) (j : chosen d m a b (scale m) z) :
    Speed d m a b (scale m) z :=
  ⟨h.τ_bounds,h.gap_bounds j,h.rate_bounds j,h.loss_bounds j⟩

theorem Data.witness (h : Data d m a b) :
    ∃ z : ℚ, b.toNat < z.den ∧ Speed d m a b (scale m) z ∧ Window d m a b z ∧
      Sufficient d m a b (floorSum b z) ∧ 1/3 < (z:ℝ) ∧ (z:ℝ)<1/2 ∧
      (a:ℝ)/2 < (z:ℝ)*b ∧ (z:ℝ)*b < (a:ℝ)-1 := by
  have t := h.a_bounds.1
  obtain ⟨z,u,j⟩ := choose_speed d m b (scale m) (by omega : 0 < a)
  have e := h.speed u
  exact ⟨z,j,e,e.window,final_budgets h.size e,e.admissible t⟩

end
end EPI.Tail
