import EPIEllipticMarkedCubicPrimitive

/-! The homogeneous relation commutes with restriction and frame change over arbitrary rings. The affine test makes no division in the target ring. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S] (d : Fin 6 → R) (Z U V : R)

theorem map_raw (f : R →+* S) :
    f (raw d Z U V) = raw (f ∘ d) (f Z) (f U) (f V) := by
  simp only [raw,map_sub,map_mul,map_pow,map_add,Function.comp_apply]

theorem scale_raw (a : R) :
    raw d (a*Z) (a*U) (a*V) = a^3 * raw d Z U V := by
  unfold raw
  ring

theorem from_affine {x y : R} (h : y^2 = d 0 + d 1*x + d 2*y + d 3*x^2 +
    d 4*(x*y) + d 5*x^3) (a : U = x*Z) (b : V = y*Z) : raw d Z U V = 0 := by
  rw [a,b]
  have e : raw d 1 x y = 0 := by simp [raw,h]
  have r := scale_raw d 1 x y Z
  rw [mul_one,mul_comm Z x,mul_comm Z y,e,mul_zero] at r
  exact r

end
end EPI.Elliptic.MarkedCubic
