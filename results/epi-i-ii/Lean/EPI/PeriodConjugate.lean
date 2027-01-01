import EPI.PeriodAngle

/-! At any complex conjugate the weighted difference is strictly inside the unit disk. Invert only for the estimate. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
variable {j n k A i m B : ℕ} {u : ℂ}

theorem contract (p : 1 ≤ ‖u‖) (h : Exceptional u n j) (g : Exceptional u m i)
    (a : 1000001 ≤ j) (b : 1000001 ≤ i) (r : j ≤ 10*n) (s : i ≤ 10*m)
    (v : n ≤ 10*j) (e : 4*i = k+4*j) (c : k ≤ 4000) :
    ‖xi u*(u^k-1)‖ < 1 := by
  obtain ⟨A,f,t,h⟩ := h
  obtain ⟨B,z,_,g⟩ := g
  have l := h.close p v t a
  have q := zero_lt_one.trans_le p
  obtain ⟨x,xs,xn,xp⟩ := h.approx p
  obtain ⟨y,ys,yn,yp⟩ := g.approx p
  have w := angle (show 100000 ≤ B by omega) (show 100000 ≤ A by omega)
    (show y ≠ 0 by rw [← norm_pos_iff,yn]; exact pow_pos q _)
    (show x ≠ 0 by rw [← norm_pos_iff,xn]; exact pow_pos q _) yp xp
  have t₀ := norm_direction (show u^(4*j) ≠ 0 by exact pow_ne_zero _ (norm_pos_iff.mp q))
  rw [← direction_pow,← direction_pow,ys,xs,e,pow_add,direction_mul,
    ← sub_one_mul,norm_mul,t₀,mul_one,norm_pow] at w
  exact unscale (xi_bound p l) (by rw [norm_pow]; exact one_le_pow₀ p)
    (by rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg u) l.le _).trans (limit c)) w

theorem Exceptional.inverse (h : Exceptional u n j) : Exceptional u⁻¹ n j := by
  obtain ⟨A,a,b,v⟩ := h
  exact ⟨A,a,b,v.inverse⟩

theorem all_conjugates (p : u ≠ 0) (h : Exceptional u n j) (g : Exceptional u m i)
    (a : 1000001 ≤ j) (b : 1000001 ≤ i) (r : j ≤ 10*n) (s : i ≤ 10*m)
    (v : n ≤ 10*j) (e : 4*i = k+4*j) (c : k ≤ 4000) :
    ‖xi u*(u^k-1)‖ < 1 := by
  rcases le_total 1 ‖u‖ with y|y
  · exact contract y h g a b r s v e c
  have l : 1 ≤ ‖u⁻¹‖ := by
    rw [norm_inv]
    exact one_le_inv₀ (norm_pos_iff.mpr p) |>.mpr y
  have d := contract l h.inverse g.inverse a b r s v e c
  have x : xi u = xi u⁻¹ := by simp [xi,add_comm]
  have t : u^k-1 = -(u^k)*(u⁻¹^k-1) := by
    rw [inv_pow,mul_sub,neg_mul,mul_inv_cancel₀ (pow_ne_zero k p)]
    ring
  rw [t,x,← mul_assoc,mul_comm (xi u⁻¹),mul_assoc,norm_mul,norm_neg,norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg u) y)) d

end
end EPI.Period
