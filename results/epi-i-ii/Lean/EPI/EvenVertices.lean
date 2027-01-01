import EPI.EvenSide

/-! Prescribed directions and their opposites. Three vertices on the
rays with slopes x,y,z have abscissae y+z, x+z, x+y respectively. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}


open EPI.Leading EPI.Matching EPI.Polar Filter Conic
namespace SplitPencil
variable {p r k x y z t l n : K} {v : Diagram}

def vertex (p r k x y z : K) := place p (k*(y+z)) ((x-r)*(y+z))

theorem spoke (p r k x y z : K) :
    Side p r k x (y+z) 0 (vertex p r k x y z) := by
  constructor <;> simp [width,xcoord,vertex,place]

theorem cross (p r k x y z : K) :
    Side p r k (-x) (y-z) (vertex p r k y x z) (vertex p r k z x y) := by
  constructor <;> simp only [width,xcoord,vertex,place] <;> ring

theorem swap (p r k x y z : K) :
    vertex p r k x y z = vertex p r k x z y := by
  unfold vertex
  rw [add_comm y]

structure Valid (x y z : K) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  sumXY : x+y ≠ 0
  sumXZ : x+z ≠ 0
  sumYZ : y+z ≠ 0

namespace Valid
variable (u : Valid x y z)
include u

theorem general (p r : K) (hk : k ≠ 0) :
    General 0 (vertex p r k x y z) (vertex p r k y x z) (vertex p r k z x y) := by
  have b := spoke p r k x y z
  have c := spoke p r k y x z
  have d := spoke p r k z x y
  have cd := cross p r k x y z
  have cb : Side p r k (-z) (-(x-y)) (vertex p r k y x z) (vertex p r k x y z) := by
    rw [swap p r k y,swap p r k x]
    exact (cross p r k z x y).rev
  constructor
  · rw [b.det c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hk u.sumYZ) u.sumXZ) (sub_ne_zero.mpr u.xy.symm)
  · rw [b.det d]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hk u.sumYZ) u.sumXY) (sub_ne_zero.mpr u.xz.symm)
  · rw [← cycle 0, c.det d]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hk u.sumXZ) u.sumXY) (sub_ne_zero.mpr u.yz.symm)
  · rw [cd.det cb,neg_sub_neg]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hk (sub_ne_zero.mpr u.yz))
      (neg_ne_zero.mpr (sub_ne_zero.mpr u.xy))) (sub_ne_zero.mpr u.xz)

end Valid

end SplitPencil

end
end EPI.Quartet
