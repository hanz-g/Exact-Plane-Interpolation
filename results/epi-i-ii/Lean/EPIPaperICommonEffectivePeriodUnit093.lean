import EPIPaperICommonEffectivePeriodPhase093

/-! I, §10.1. The signed algebraic integer and contraction at every conjugate. -/

namespace EPI.Period
noncomputable section
set_option autoImplicit false

section
/-! The ratio of the signed leading terms is the indicated power with a single sign. -/
variable {K L : Type*} [Field K] [Field L] {x s : K} {A j n i m k B : ℕ}

theorem SignedTrace.row (h : SignedTrace x s j A) : Row x j A := by
  unfold Row Test
  rw [← pow_mul,← pow_mul]
  obtain ⟨q,d⟩ := h
  rcases sq_eq_one_iff.mp q with rfl|rfl
  · left; rwa [one_mul] at d
  · right; rwa [neg_one_mul,← sub_eq_add_neg] at d

theorem sign_product {t : K} (q : s^2 = 1) (p : t^2 = 1) : (t*s)^2 = 1 := by
  rw [mul_pow,q,p,one_mul]

theorem relative_sign_power {t : K} (h : s^2 = 1) (e : 2*i = k+2*j) :
    (t*s*x^k) * (s*x^(2*j)) = t*x^(2*i) := by
  rw [e,pow_add,← mul_assoc,mul_right_comm (t*s),mul_assoc t s s,← sq,h,mul_one,mul_assoc]
end

section
/-! The signed algebraic integer contracts for each conjugate outside the unit disk. -/
variable {u s t z w : ℂ} {A j n i m k B : ℕ}

theorem contract_signed (p : 1 ≤ ‖u‖)
    (h : SignedTrace u s j A) (g : SignedTrace u t i B)
    (a : 1000001 ≤ j) (v : n ≤ 10*j) (d : 4*A ≤ (n+1)^2)
    (r : 100000 ≤ A) (b : 100000 ≤ B)
    (e : 2*i = k+2*j) (c : k ≤ 20000) : ‖xi u * (t*s*u^k-1)‖ < 1 := by
  have q : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le p)
  have hx : s*u^(2*j) ≠ 0 :=
    mul_ne_zero (norm_pos_iff.mp (by rw [sign_norm h.1]; norm_num)) (pow_ne_zero _ q)
  have hy : (t*s*u^k)*(s*u^(2*j)) ≠ 0 := by
    rw [relative_sign_power h.1 e]
    exact mul_ne_zero (norm_pos_iff.mp (by rw [sign_norm g.1]; norm_num)) (pow_ne_zero _ q)
  have z := angle_signed r b hx hy (h.close_main p)
    (by rw [relative_sign_power h.1 e]; exact g.close_main p)
  rw [norm_pow] at z
  have l : ‖t*s*u^k‖ = ‖u‖^k := by
    rw [norm_mul,sign_norm (sign_product h.1 g.1),one_mul,norm_pow]
  exact sign_unscale (xi_bound p (h.row.close p v d a))
    (by rw [l]; exact one_le_pow₀ p)
    (by rw [l]; exact large_jump p (h.row.power p v d (by omega)) a c) z
end

section
/-! Inversion covers the conjugates inside the unit disk with the same sign. -/
variable {u s t z w : ℂ} {A j n i m k B : ℕ}

theorem signed_inverse (q : z^2 = 1) (p : u ≠ 0) (k : ℕ) :
    z*u^k-1 = -(z*u^k)*(z*u⁻¹^k-1) := by
  have f : (z*u^k)*(z*u⁻¹^k) = 1 := by
    rw [mul_mul_mul_comm,← sq,q,one_mul,inv_pow,mul_inv_cancel₀ (pow_ne_zero k p)]
  rw [neg_mul,mul_sub,f,mul_one,neg_sub]

theorem all_signed (p : u ≠ 0) (h : SignedTrace u s j A) (g : SignedTrace u t i B)
    (a : 1000001 ≤ j) (v : n ≤ 10*j) (d : 4*A ≤ (n+1)^2)
    (r : 100000 ≤ A) (b : 100000 ≤ B)
    (e : 2*i = k+2*j) (c : k ≤ 20000) : ‖xi u * (t*s*u^k-1)‖ < 1 := by
  rcases le_total 1 ‖u‖ with y|y
  · exact contract_signed y h g a v d r b e c
  have l : 1 ≤ ‖u⁻¹‖ := by
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr p)).mpr y
  have m := contract_signed l h.inverse g.inverse a v d r b e c
  have x : xi u = xi u⁻¹ := by simp [xi,add_comm]
  have w := sign_product h.1 g.1
  rw [signed_inverse w p k,x,mul_left_comm,norm_mul,norm_neg,norm_mul,
    sign_norm w,one_mul,norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg u) y)) m
end

section
/-! The signed expression is a nonzero algebraic integer. -/
variable {K L : Type*} [Field K] [Field L] {x s : K} {A j n i m k B : ℕ}

theorem signed_integral (h : Row x j A) (s₀ : s^2 = 1)
    (p : x ≠ 0) (l : 3 ≤ j) (k : ℕ) :
    IsIntegral ℤ (xi x*(s*x^k-1)) := by
  have v := h.integral p l
  have g := h.inverse.integral (inv_ne_zero p) l
  exact ((v.pow 2).add (g.pow 2)).mul (((sign_integral s₀).mul (v.pow k)).sub isIntegral_one)

theorem signed_ne (p : x ≠ 0) (z : Aperiodic x) (q : 0 < k) (s₀ : s^2 = 1) :
    xi x * (s*x^k-1) ≠ 0 := by
  refine mul_ne_zero (z.xi p) (sub_ne_zero.mpr ?_)
  intro h
  apply z (k*2) (by omega)
  have a := congrArg (fun u : K => u^2) h
  rw [pow_mul]
  simpa only [mul_pow,s₀,one_mul,one_pow] using a
end

end
end EPI.Period
