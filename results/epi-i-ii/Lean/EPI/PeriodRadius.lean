import EPI.PeriodApprox

/-! Every conjugate with absolute value at least one lies in a single narrow annulus. This estimate uses no logarithms or height input. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
variable {j n k A : ℕ} {u : ℂ}

theorem Row.power (h : Row u j A) (p : 1 ≤ ‖u‖) (v : n ≤ 10*j) (w : 4*A ≤ (n+1)^2)
    (l : 3 ≤ j) : ‖u‖^(j-2) ≤ 11*j := by
  have g : ‖xi u‖^2 ≤ 4*‖u‖^4 := by
    have a : 1 ≤ ‖u‖^2 := one_le_pow₀ p
    have d : ‖xi u‖ ≤ 2*‖u‖^2 := by linarith only [xi_le u p,a]
    calc
      _ ≤ (2*‖u‖^2)^2 := pow_le_pow_left₀ (norm_nonneg _) d _
      _ = _ := by ring
  have z : ‖u‖^(2*j) ≤ (11*(j:ℝ))^2*‖u‖^4 := by
    apply (h.growth p).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (coefficient v w l)
      (pow_nonneg (norm_nonneg u) 4))
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) A),
      show 1 ≤ ‖u‖^4 by exact one_le_pow₀ p]
  rw [show 2*j = (j-2)*2+4 by omega,pow_add,pow_mul] at z
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    ((mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le p) 4)).mp z)

theorem Row.close (h : Row u j A) (p : 1 ≤ ‖u‖) (v : n ≤ 10*j) (w : 4*A ≤ (n+1)^2)
    (l : 1000001 ≤ j) : ‖u‖ < radius :=
  EPI.Period.close l (h.power p v w (by omega))

theorem xi_bound (p : 1 ≤ ‖u‖) (t : ‖u‖ < radius) : ‖xi u‖ ≤ 2.01 := by
  refine (xi_le u p).trans ?_
  refine le_trans (add_le_add (pow_le_pow_left₀ (norm_nonneg u) t.le 2) le_rfl) ?_
  unfold radius
  norm_num

end
end EPI.Period
