import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import EPIEllipticMarkedCubicCoefficientChange

/-! The standard affine equation is the Z = 1 specialization of the same homogeneous form. This works over the coordinate ring, without injectivity assumptions. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {S : Type*} [CommRing S]

theorem affine_iff (x y : R) :
    W.toAffine.Equation x y ↔ form W 1 x y = 0 := by
  rw [Affine.equation_iff, form,sub_eq_zero]
  simp only [one_pow,mul_one]

theorem scaled_affine (c : R →+* S) (x y : S) (d : Fin 6 → R)
    (h : y^2 = c (d 0) + c (d 1)*x + c (d 2)*y + c (d 3)*x^2 +
      c (d 4)*(x*y) + c (d 5)*x^3) :
    ((curve d).map c).toAffine.Equation (c (d 5)*x) (c (d 5)*y) := by
  rw [affine_iff,map_curve]
  have e := primitive 1 x y (c ∘ d)
  simp only [raw,Function.comp_apply,one_pow,mul_one,h,sub_self,mul_zero] at e
  exact e

end
end EPI.Elliptic.MarkedCubic
