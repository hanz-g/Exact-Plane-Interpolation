import EPIEllipticMarkedCubicPrimitive

/-! The standard triangular substitution on a cubic acts on sections of one and the same invertible sheaf. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
  (c : VariableChange R) (Z X Y : R)

def xChange (c : VariableChange R) (Z X : R) :=
  (c.u : R)^2 * X + c.r * Z

def yChange (c : VariableChange R) (Z X Y : R) :=
  (c.u : R)^3 * Y + (c.u : R)^2 * c.s * X + c.t * Z

private theorem cancel_scale (n : ℕ) (a : R) :
    (c.u : R)^n * ((↑(c.u⁻¹) : R)^n * a) = a := by
  rw [← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul]

theorem change_form :
    form W Z (xChange c Z X) (yChange c Z X Y) =
      (c.u : R)^6 * form (c • W) Z X Y := by
  rw [form,form]
  calc
    _ = (c.u : R)^6 * Y^2*Z + (c.u : R)^5 *
          ((c.u : R) * (c • W).a₁) * X*Y*Z +
          (c.u : R)^3 * ((c.u : R)^3 * (c • W).a₃) * Y*Z^2 -
        ((c.u : R)^6 * X^3 + (c.u : R)^4 *
          ((c.u : R)^2 * (c • W).a₂) * X^2*Z +
          (c.u : R)^2 * ((c.u : R)^4 * (c • W).a₄) * X*Z^2 +
          ((c.u : R)^6 * (c • W).a₆) * Z^3) := by
      rw [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
        variableChange_a₆,cancel_scale,cancel_scale,cancel_scale,cancel_scale,
        ← mul_assoc (c.u:R) (↑c.u⁻¹ : R), Units.mul_inv,one_mul]
      unfold xChange yChange
      ring
    _ = _ := by ring

theorem change_iff :
    form W Z (xChange c Z X) (yChange c Z X Y) = 0 ↔
      form (c • W) Z X Y = 0 := by
  rw [change_form]
  exact (c.u.isUnit.pow 6).mul_right_eq_zero

end
end EPI.Elliptic.MarkedCubic
