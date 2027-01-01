import EPI.PeriodProjection

/-! Two close directions yield one uniform estimate, even when the common endpoint factor is very small. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
variable {z w P : ℂ} {A B : ℕ}

theorem angle (a : 100000 ≤ A) (b : 100000 ≤ B) (h : z ≠ 0) (g : w ≠ 0)
    (p : ‖z-(A:ℂ)*P‖ ≤ 3) (q : ‖w-(B:ℂ)*P‖ ≤ 3) :
    ‖P‖*‖direction z^2-direction w^2‖ ≤ 0.00024 := by
  have r : ‖P‖*‖direction z-direction w‖ ≤ 0.00012 := by
    have v := norm_sub_le _ _ |>.trans (add_le_add (point a h p) (point b g q))
    rw [sub_sub_sub_cancel_right,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] at v
    linarith only [v]
  have l : ‖direction z+direction w‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_direction h,norm_direction g]
    norm_num
  rw [sq_sub_sq, mul_comm (direction z+direction w),norm_mul,← mul_assoc]
  refine (mul_le_mul r l (norm_nonneg _) (by norm_num)).trans ?_
  norm_num

theorem distance (p : ‖z‖^2*‖w-1‖ ≤ 0.00024) (h : ‖w‖ = 1) :
    ‖z‖*‖w-1‖ < 0.022 := by
  have y : ‖w-1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,h]
    norm_num
  have t := mul_le_mul p y (norm_nonneg _) (by norm_num)
  have v : (‖z‖*‖w-1‖)^2 < 0.022^2 := by linarith only [t]
  exact lt_of_not_ge fun g => v.not_ge (pow_le_pow_left₀ (by norm_num) g _)

theorem unscale (p : ‖z‖ ≤ 2.01) (h : 1 ≤ ‖w‖) (b : ‖w‖ ≤ 1.25)
    (t : ‖z‖^2*‖direction w-1‖ ≤ 0.00024) : ‖z*(w-1)‖ < 1 := by
  have v := show w ≠ 0 from norm_ne_zero_iff.mp (by linarith only [h])
  have k : ‖w-direction w‖ ≤ 0.25 := by
    rw [show w-direction w = ((‖w‖:ℂ)-1)*direction w by
      rw [sub_mul,direction_scale,one_mul],norm_mul,norm_direction v,mul_one,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [b]
  have a := distance t (norm_direction v)
  have e := mul_le_mul p k (norm_nonneg _) (by norm_num)
  rw [norm_mul]
  have u : ‖w-1‖ ≤ ‖w-direction w‖+‖direction w-1‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (w-direction w) (direction w-1)
  linarith only [mul_le_mul_of_nonneg_left u (norm_nonneg z),e,a]

end
end EPI.Period
