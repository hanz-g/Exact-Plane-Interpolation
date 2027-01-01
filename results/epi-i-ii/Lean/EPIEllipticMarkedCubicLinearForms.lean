import EPIEllipticMarkedCubicAxes

/-! The inverse triangular map on linear forms preserves every section and every incidence, including the line at infinity. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
  (c : VariableChange R) (Z X Y : R)
variable (g : Axes R)

theorem Axes.middle_identity (b d : R) :
    g.middle b d * (g.xUnit:R) + g.last d * ((g.xUnit:R) * g.change.s) = b := by
  unfold middle
  rw [sub_mul, mul_comm (↑g.xUnit⁻¹ : R),mul_assoc b,Units.inv_mul, mul_one]
  ring

theorem Axes.read {V : Type*} [AddCommGroup V] [Module R V]
    (z x y : V) (a b d : R) :
    g.initial a b d • z + g.middle b d • g.first z x + g.last d • g.second z x y =
      a • z + b • x + d • y := by
  have ha : g.initial a b d + g.middle b d * g.change.r + g.last d * g.change.t = a := by
    unfold initial
    ring
  have hd : g.last d * (g.yUnit:R) = d := by
    rw [last, mul_comm (↑g.yUnit⁻¹ : R), mul_assoc, Units.inv_mul,mul_one]
  unfold first second
  simp only [smul_add,smul_smul]
  conv_rhs =>
    arg 1
    arg 1
    rw [← ha]
  conv_rhs =>
    arg 1
    arg 2
    rw [← g.middle_identity b d]
  conv_rhs =>
    arg 2
    rw [← hd]
  simp only [add_smul]
  abel

theorem Axes.atPoint (x y a b d : R) :
    g.initial a b d + g.middle b d * g.first 1 x + g.last d * g.second 1 x y =
      a + b*x + d*y := by
  simpa only [smul_eq_mul,mul_one] using g.read (1 : R) x y a b d

end
end EPI.Elliptic.MarkedCubic
