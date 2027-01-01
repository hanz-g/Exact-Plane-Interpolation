import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Tactic.Ring

/-! Homogeneous Weierstrass equation for the six actual labelled coefficients. No root extraction is involved. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
  (c : VariableChange R) (Z X Y : R)

def form : R :=
  Y^2*Z + W.a₁*X*Y*Z + W.a₃*Y*Z^2 -
    (X^3 + W.a₂*X^2*Z + W.a₄*X*Z^2 + W.a₆*Z^3)

def curve (d : Fin 6 → R) : WeierstrassCurve R :=
  ⟨-d 4, d 3, -(d 5 * d 2), d 5 * d 1, (d 5)^2 * d 0⟩

def raw (d : Fin 6 → R) (Z X Y : R) : R :=
  Y^2*Z - (d 0 * Z^3 + d 1 * X*Z^2 + d 2 * Y*Z^2 + d 3 * X^2*Z +
    d 4 * (X*Y)*Z + d 5 * X^3)

theorem primitive (d : Fin 6 → R) :
    form (curve d) Z (d 5*X) (d 5*Y) = d 5^2 * raw d Z X Y := by
  unfold form curve raw
  ring

theorem primitive_iff (d : Fin 6 → R) (h : IsUnit (d 5)) :
    form (curve d) Z (d 5*X) (d 5*Y) = 0 ↔ raw d Z X Y = 0 := by
  rw [primitive]
  exact (h.pow 2).mul_right_eq_zero

end
end EPI.Elliptic.MarkedCubic
