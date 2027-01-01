import EPIEllipticMarkedCubicRigidCoefficients

/-! Three linear equations and the two moduli weights recognize a change of variables before passing to the field of fractions. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (W W' : WeierstrassCurve R)
variable (c : VariableChange R)

omit [IsDomain R] [CharZero R] in
private theorem cancel_unit (n : ℕ) {z x : R} (h : z = (c.u:R)^n * x) :
    (↑c.u⁻¹ : R)^n * z = x := by
  rw [h,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]

theorem recognize_change
    (s : W.a₁ + 2*c.s = (c.u:R)*W'.a₁)
    (r : W.b₂ + 12*c.r = (c.u:R)^2*W'.b₂)
    (t : W.a₃ + c.r*W.a₁ + 2*c.t = (c.u:R)^3*W'.a₃)
    (a : W.c₄ = (c.u:R)^4*W'.c₄)
    (b : W.c₆ = (c.u:R)^6*W'.c₆) :
    c • W = W' := by
  apply eq_of_five
  · rw [variableChange_a₁,s,← mul_assoc,Units.inv_mul,one_mul]
  · rw [variableChange_b₂]; exact cancel_unit c 2 r
  · rw [variableChange_a₃]; exact cancel_unit c 3 t
  · rw [variableChange_c₄]; exact cancel_unit c 4 a
  · rw [variableChange_c₆]; exact cancel_unit c 6 b

end
end EPI.Elliptic.MarkedCubic
