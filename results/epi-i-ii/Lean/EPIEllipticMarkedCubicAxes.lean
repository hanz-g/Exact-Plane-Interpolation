import EPIEllipticMarkedCubicTriangular

/-! A change of Weierstrass variables after scaling both affine coordinates by the same unit. It acts on any module of sections. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
  (c : VariableChange R) (Z X Y : R)

structure Axes (R : Type*) [CommRing R] where
  change : VariableChange R
  lead : Rˣ

namespace Axes
variable (g : Axes R)

def xUnit : Rˣ := g.change.u ^ 2 * g.lead
def yUnit : Rˣ := g.change.u ^ 3 * g.lead

variable {V : Type*} [AddCommGroup V] [Module R V]
def first (Z X : V) := (g.xUnit:R) • X + g.change.r • Z
def second (Z X Y : V) :=
  (g.yUnit:R) • Y + ((g.xUnit:R)*g.change.s) • X + g.change.t • Z

def last (d : R) := (↑g.yUnit⁻¹ : R) * d
def middle (b d : R) := (↑g.xUnit⁻¹ : R) * b - g.change.s * g.last d
def initial (a b d : R) := a - g.change.r * g.middle b d - g.change.t * g.last d

theorem infinity (d : R) : g.last d = 0 ↔ d = 0 :=
  g.yUnit⁻¹.isUnit.mul_right_eq_zero

theorem first_eq : g.first Z X = xChange g.change Z (g.lead*X) := by
  simp only [first,xUnit,smul_eq_mul,Units.val_mul,Units.val_pow_eq_pow_val,xChange]
  ring

theorem second_eq : g.second Z X Y = yChange g.change Z (g.lead*X) (g.lead*Y) := by
  simp only [second,xUnit,yUnit,smul_eq_mul,Units.val_mul,Units.val_pow_eq_pow_val,yChange]
  ring

theorem equation (d : Fin 6 → R) (hl : (g.lead:R) = d 5)
    (he : g.change • W = curve d) :
    form W Z (g.first Z X) (g.second Z X Y) = 0 ↔ raw d Z X Y = 0 := by
  rw [first_eq,second_eq,change_iff,he,hl]
  exact primitive_iff Z X Y d (hl ▸ g.lead.isUnit)

end Axes

end
end EPI.Elliptic.MarkedCubic
