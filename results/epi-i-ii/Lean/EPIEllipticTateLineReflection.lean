import EPIEllipticTateLineColumns

/-! Reflection in a half period and exchange of the two coordinates after one shift. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {q : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}


omit [CompleteSpace K] [IsUltrametricDist K] in
theorem shift_theta (q : Kˣ) (z : Kˣ) :
    tateTheta q (q*z) = -(↑(z⁻¹):K) * tateTheta q z := by
  simp

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem mirror (q : Kˣ) (z : Kˣ) :
    (z : K) * tateTheta q z⁻¹ = -tateTheta q z := by
  rw [tateTheta_inv]
  simp

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem reflect (q : Kˣ) (z : Kˣ) :
    tateTheta (q^2) (q*z⁻¹) = tateTheta (q^2) (q*z) := by
  rw [show q*z = q^2*(q*z⁻¹)⁻¹ by rw [mul_inv,inv_inv,sq,mul_assoc q q,mul_inv_cancel_left],shift_theta (q^2),inv_inv,
    neg_mul,mirror (q^2),neg_neg]

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem left_step (q p z : Kˣ) : left q p (q*z) = (p:K) * right q p z := by
  unfold left right
  rw [neg_mul,neg_mul,show (p^2)⁻¹*(q*z) = q*(p^2)⁻¹*z by ac_rfl]

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem right_step (q : Kˣ) (p z : Kˣ) :
    right q p (q*z) = ↑(p*z⁻¹) * left q p z := by
  unfold left right
  rw [neg_mul,neg_mul,show q*(p^2)⁻¹*(q*z) = q^2*((p^2)⁻¹*z) by rw [sq q];ac_rfl,
    ← mul_neg,shift_theta (q^2),inv_neg,Units.val_neg,neg_neg,
    show ((p^2)⁻¹*z)⁻¹ = p*z⁻¹*p by rw [mul_inv,inv_inv,sq,mul_right_comm],Units.val_mul, mul_assoc]

end
end EPI.Elliptic.TateLine
