import EPIEllipticMarkedCubicSmoothSpecialization

/-! Transport the affine point and both dehomogenized coordinates along exactly the coefficient map used for the cubic. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
  (c : VariableChange R) (Z X Y : R)
variable (g : Axes R)
variable {S : Type*} [CommRing S] (φ : R →+* S)

theorem Axes.rescale {x y : S} (a : φ X = x*φ Z) (b : φ Y = y*φ Z) :
    φ (g.first Z X) = (g.map φ).first 1 x * φ Z ∧
    φ (g.second Z X Y) = (g.map φ).second 1 x y * φ Z := by
  unfold Axes.first Axes.second
  rw [g.map_xUnit,g.map_yUnit]
  simp only [smul_eq_mul,map_mul,map_add,a,b]
  change _ = (_ * _ + φ g.change.r * 1)*_ ∧
      _ = (_ * _ + _ * (φ g.change.s) * _ + φ g.change.t * 1)*_
  constructor <;> ring

theorem raw_on_affine (d : Fin 6 → R) (h : raw d Z X Y = 0)
    {r t : S} (z : IsUnit (φ Z)) (x : φ X = r*φ Z) (y : φ Y = t*φ Z) :
    raw (φ ∘ d) 1 r t = 0 := by
  apply (z.pow 3).mul_right_eq_zero.mp
  have e : raw (φ ∘ d) (φ Z) (φ X) (φ Y) = 0 := by
    simpa only [raw,Function.comp_apply,map_mul,map_sub,map_add,map_pow,map_zero] using congrArg φ h
  rw [x,y] at e
  unfold raw at e ⊢
  linear_combination e

end
end EPI.Elliptic.MarkedCubic
