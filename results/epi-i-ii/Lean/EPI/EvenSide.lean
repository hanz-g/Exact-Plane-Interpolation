import EPI.ConicProjection
import EPI.QuartetSymmetric

/-! Two independent linear forms and the two opposite directions of a
split conic. Coordinate differences avoid division by a chosen slope. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}


open EPI.Leading EPI.Matching EPI.Polar Filter Conic
namespace SplitPencil
variable {p r k x y z t l n : K} {v : Diagram}

def second (p r k : K) : R K := C r * axis p + C k * X 1

structure Side (p r k x l : K) (a b : K × K) : Prop where
  wide : width p a b = k*l
  high : b.2-a.2 = (x-r)*l

namespace Side
variable (u : Side p r k x l a b)
include u

theorem slope (hk : k ≠ 0) (hl : l ≠ 0) {s : K} (e : x = r+k*s) :
    Along p s a b := by
  constructor
  · rw [u.wide]
    exact mul_ne_zero hk hl
  · rw [u.high,u.wide,e]
    ring

theorem rev : Side p r k x (-l) b a := by
  constructor
  · rw [width,← neg_sub,← width,u.wide,mul_neg]
  · rw [← neg_sub,u.high,mul_neg]

theorem det (h : Side p r k y n a c) :
    area a b c = k*l*n*(y-x) := by
  have e : area a b c = width p a b*(c.2-a.2) - (b.2-a.2)*width p a c := by
    unfold area width xcoord
    ring
  rw [e,u.wide,h.wide,u.high,h.high]
  ring

theorem leading :
    top 1 (eqn a b) = C l * (second p r k - C x * axis p) := by
  have e : b.1-a.1 = k*l+p*((x-r)*l) := by
    have w := u.wide
    unfold width xcoord at w
    linear_combination w + p*u.high
  have z (j : Fin 2) (t : K) : top 1 (X j - C t) = (X j : R K) := by
    have h : top 1 (C t : R K) = 0 :=
      (Leading.vanish (by simp)).mpr (Or.inr (by simp))
    rw [map_sub,h,sub_zero]
    exact homogeneousComponent_eq_self (isHomogeneous_X ..)
  rw [eqn,e,u.high,map_sub,← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul,z,z]
  simp only [smul_eq_C_mul,map_sub,map_add,map_mul,second,axis]
  ring

end Side

end SplitPencil

end
end EPI.Quartet
