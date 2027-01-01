import EPI.PeriodRadius

/-! Measure the angular error after multiplying by the length of the reference vector. No division by the endpoint factor is necessary. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
noncomputable def direction (z : ℂ) := z/(‖z‖:ℂ)

theorem norm_direction {z : ℂ} (h : z ≠ 0) : ‖direction z‖ = 1 := by
  rw [direction,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem direction_mul (z w : ℂ) : direction (z*w) = direction z*direction w := by
  rw [direction,direction,direction,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

theorem direction_pow (z : ℂ) (n : ℕ) : direction (z^n) = direction z^n := by
  rw [direction,direction,norm_pow,Complex.ofReal_pow,div_pow]

theorem direction_scale (z : ℂ) : (‖z‖:ℂ)*direction z = z := by
  by_cases h : z=0
  · simp [h]
  exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)

theorem project {z y : ℂ} (h : z ≠ 0) (p : ‖z-y‖ ≤ 3) :
    ‖(‖y‖:ℂ)*direction z-y‖ ≤ 6 := by
  have a : ‖((‖y‖:ℂ)-‖z‖)*direction z‖ ≤ 3 := by
    rw [norm_mul,norm_direction h,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le y z).trans (by rwa [norm_sub_rev])
  rw [show (‖y‖:ℂ)*direction z-y = ((‖y‖:ℂ)-‖z‖)*direction z+(z-y) by
    rw [sub_mul,direction_scale]; ring]
  exact (norm_add_le _ _).trans (by linarith only [p,a])

theorem point {z P : ℂ} {A : ℕ} (a : 100000 ≤ A) (h : z ≠ 0)
    (p : ‖z-(A:ℂ)*P‖ ≤ 3) :
    ‖(‖P‖:ℂ)*direction z-P‖ ≤ 0.00006 := by
  have t := project h p
  rw [norm_mul,Complex.norm_natCast,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_assoc,← mul_sub,norm_mul,Complex.norm_natCast] at t
  have y : (100000:ℝ) ≤ A := by exact_mod_cast a
  have q := mul_le_mul_of_nonneg_right y (norm_nonneg ((‖P‖:ℂ)*direction z-P))
  linarith only [t,q]

end
end EPI.Period
