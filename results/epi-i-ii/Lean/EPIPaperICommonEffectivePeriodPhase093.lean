import EPI.PeriodChoice

/-! I, §10.1. Signed trace and direct growth at the full jump cutoff. -/

namespace EPI.Period
noncomputable section
set_option autoImplicit false

section
/-! A direct estimate at the upper endpoint of both effective ranges. -/
variable {h j k : ℕ} {x : ℝ}

/-- The one numerical comparison needed beyond the million checks.
It is uniform for exponent jumps up to twenty thousand. -/
theorem large_block (a : 49 ≤ h) :
    11 * (20000 * ((h : ℝ) + 1) + 1) < (7/5 : ℝ) ^ h := by
  induction h, a using Nat.le_induction with
  | base => norm_num
  | succ m h ih =>
    have l : (49 : ℝ) ≤ m := by exact_mod_cast h
    rw [pow_succ,Nat.cast_succ]
    linarith only [l,ih]

theorem large_jump (p : 1 ≤ x) (v : x^(j-2) ≤ 11*j) (a : 1000001 ≤ j)
    (c : k ≤ 20000) : x^k ≤ 7/5 := by
  let h := (j-2)/20000
  have u : 49 ≤ h := by unfold h; omega
  have d : j ≤ 20000 * (h+1) + 1 := by unfold h; omega
  have q : k * h ≤ j-2 :=
    (Nat.mul_le_mul_right h c).trans (Nat.mul_div_le (j-2) 20000)
  by_contra! g
  have r := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/5) g.le h
  rw [← pow_mul] at r
  have s := (large_block u).trans_le (r.trans ((pow_le_pow_right₀ p q).trans v))
  have e : (j : ℝ) ≤ 20000 * ((h:ℝ)+1)+1 := by exact_mod_cast d
  linarith only [s,e]
end

section
/-! The trace sign is preserved by every embedding and by inversion of the parameter. -/
variable {K L : Type*} [Field K] [Field L] {x s : K} {A j n i m k B : ℕ}

/-- Keep the sign before passing to any conjugate, so the jump in the
power of the unit is only twice the gap between the exponents. -/
def SignedTrace (x s : K) (j A : ℕ) : Prop :=
  s^2 = 1 ∧ 2+s*(x^(2*j)+x⁻¹^(2*j)) = (A:K)*(xi x)^2

theorem Row.signed (h : Row x j A) : ∃ s, SignedTrace x s j A := by
  unfold Row Test at h
  rw [← pow_mul,← pow_mul] at h
  rcases h with h|h
  · exact ⟨1,one_pow _,by rw [one_mul]; exact h⟩
  · exact ⟨-1,by simp,by rw [neg_one_mul,← sub_eq_add_neg]; exact h⟩

theorem SignedTrace.map (h : SignedTrace x s j A) (f : K →+* L) :
    SignedTrace (f x) (f s) j A := by
  unfold SignedTrace xi at *
  exact ⟨by rw [← map_pow,h.1,map_one],by simpa [map_ofNat] using congrArg f h.2⟩

theorem SignedTrace.inverse (h : SignedTrace x s j A) : SignedTrace x⁻¹ s j A := by
  refine ⟨h.1,?_⟩
  rw [xi,inv_inv,add_comm (x⁻¹^(2*j)),add_comm (x⁻¹^2)]
  exact h.2

theorem sign_integral (h : s^2 = 1) : IsIntegral ℤ s := by
  rcases sq_eq_one_iff.mp h with rfl|rfl
  · exact isIntegral_one
  · exact isIntegral_one.neg
end

section
/-! The first-power phase estimate, with the original sign retained. -/
variable {u s t z w : ℂ} {A j n i m k B : ℕ}

theorem sign_norm (h : s^2 = 1) : ‖s‖ = 1 := by
  rcases sq_eq_one_iff.mp h with rfl|rfl <;> simp

theorem SignedTrace.close_main (h : SignedTrace u s j A) (p : 1 ≤ ‖u‖) :
    ‖s * u^(2*j) - (A:ℂ) * (xi u)^2‖ ≤ 3 := by
  have r : ‖u⁻¹^(2*j)‖ ≤ 1 := by
    rw [norm_pow,norm_inv]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ p)
  rw [← h.2,show s*u^(2*j)-(2+s*(u^(2*j)+u⁻¹^(2*j))) =
      -(2+s*u⁻¹^(2*j)) by ring,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,sign_norm h.1,one_mul]
  linarith only [r,show ‖(2 : ℂ)‖ = 2 by norm_num]

theorem angle_signed {P : ℂ} (a : 100000 ≤ A) (b : 100000 ≤ B)
    (h : z ≠ 0) (g : w*z ≠ 0)
    (p : ‖z-(A:ℂ)*P‖ ≤ 3) (q : ‖w*z-(B:ℂ)*P‖ ≤ 3) :
    ‖P‖ * ‖direction w-1‖ ≤ 0.00024 := by
  have v := (norm_sub_le _ _).trans (add_le_add (point b g q) (point a h p))
  rw [sub_sub_sub_cancel_right,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),direction_mul,← sub_one_mul,norm_mul,norm_direction h,mul_one] at v
  linarith only [v]
end

section
/-! Pass from the argument bound to contraction at modulus seven fifths. -/
variable {u s t z w : ℂ} {A j n i m k B : ℕ}

theorem sign_unscale (p : ‖z‖ ≤ 2.01) (h : 1 ≤ ‖w‖) (b : ‖w‖ ≤ 7/5)
    (t : ‖z‖^2 * ‖direction w-1‖ ≤ 0.00024) : ‖z*(w-1)‖ < 1 := by
  have v : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le h)
  have r : ‖w-direction w‖ ≤ 2/5 := by
    rw [show w-direction w = ((‖w‖:ℂ)-1)*direction w by
      rw [sub_mul,direction_scale,one_mul],norm_mul,norm_direction v,mul_one,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [b]
  have a := distance t (norm_direction v)
  rw [norm_mul]
  have e : ‖w-1‖ ≤ ‖w-direction w‖+‖direction w-1‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (w-direction w) (direction w-1)
  linarith only [mul_le_mul_of_nonneg_left e (norm_nonneg z),
    mul_le_mul p r (norm_nonneg _) (by norm_num),a]
end

end
end EPI.Period
