import EPIEllipticTateLineDeterminantShift

/-! Cancel the determinant only away from its two zero classes. No choice of values at poles enters the Laurent coefficient identity. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}


omit [CompleteSpace K] [IsUltrametricDist K] in
theorem remove_det (n : ℕ) (a p z : Kˣ) (N i : ℤ) {f g : K}
    (h : det q p z ≠ 0)
    (e : det q p (q*z)^n * f = ↑(a*z^(-N-i)) * (det q p z^n * g)) :
    ((-1:K)^n * (↑(p^n/a) : K)) * f = ↑(z^((n:ℤ)-N-i)) * g := by
  have k : ((↑((-p*z⁻¹)^n) : K)) * f = ↑(a*z^(-N-i)) * g := by
    rw [det_step,mul_pow,mul_comm _ (det q p z^n),mul_assoc,
      mul_left_comm _ (det q p z^n)] at e
    rw [Units.val_pow_eq_pow_val]
    exact mul_left_cancel₀ (pow_ne_zero n h) e
  have l : ((-1:K)^n * ↑(p^n/a)) = ↑(((-p*z⁻¹)^n) * (z^n/a)) := by
    rw [mul_pow,div_eq_mul_inv (z^n),← mul_assoc,mul_assoc ((-p)^n),← mul_pow,inv_mul_cancel,one_pow,
      mul_one,← div_eq_mul_inv]
    simp only [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,Units.val_neg]
    rw [show -(p:K) = -1 * (p:K) by ring,mul_pow]
    ring
  rw [l,Units.val_mul,mul_right_comm,k,mul_right_comm _ g,← Units.val_mul]
  have v : a*z^(-N-i)*(z^n/a) = z^((n:ℤ)-N-i) := by
    rw [mul_comm a,mul_assoc,mul_div_cancel,← zpow_natCast,← zpow_add]
    congr 1
    omega
  rw [v]

end
end EPI.Elliptic.TateLine
