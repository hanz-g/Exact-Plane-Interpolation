import EPI.ConicTriangle

/-! The escaping point lies on the fixed XY conic. This gives the
same pencil as in the star computation, with δ=t u(t) and u(0)=−1. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

namespace Triangle
variable (p x y z t : K)

def den (x y t : K) := 1-x*y*t
def pathX (x y z t : K) := -z * (den x y t)⁻¹
def point := place p (pathX x y z t) t⁻¹

def numerator (x y z t : K) := 1+t*(pathX x y z t^2+(z-x-y)*pathX x y z t)
def denominator (x y z t : K) :=
  1+t*(z*(x+y)-x*y)-t^2*(x*y*z)*pathX x y z t
def unit (x y z t : K) := -numerator x y z t * (denominator x y z t)⁻¹

theorem den_regular : Regular (den x y) :=
  (regular_const 1).sub ((regular_const (x*y)).mul (param K))

theorem path_regular : Regular (pathX x y z) :=
  (regular_const (-z)).mul ((den_regular x y).inv (by simp [den]))

theorem numerator_regular : Regular (numerator x y z) :=
  (regular_const 1).add ((param K).mul (((path_regular x y z).pow 2).add
    ((regular_const (z-x-y)).mul (path_regular x y z))))

theorem denominator_regular : Regular (denominator x y z) :=
  ((regular_const 1).add ((param K).mul (regular_const (z*(x+y)-x*y)))).sub
    ((((param K).pow 2).mul (regular_const (x*y*z))).mul (path_regular x y z))

theorem unit_regular : Regular (unit x y z) :=
  (numerator_regular x y z).neg.mul
    ((denominator_regular x y z).inv (by simp [denominator]))

theorem unit_initial : unit x y z 0 = -1 := by simp [unit,numerator,denominator]

theorem path_identity (h : den x y t ≠ 0) : den x y t * pathX x y z t = -z := by
  rw [pathX,mul_comm (-z),← mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem unit_identity (h : denominator x y z t ≠ 0) :
    unit x y z t * denominator x y z t = -numerator x y z t := by
  rw [unit,mul_assoc,inv_mul_cancel₀ h,mul_one]

end Triangle

end
end EPI.Quartet.Conic
