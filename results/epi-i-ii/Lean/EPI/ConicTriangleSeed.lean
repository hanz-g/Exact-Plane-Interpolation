import EPI.ConicTrianglePosition
import EPI.ConicStarSeed

/-! All three order-one base lifts are fixed conics. The cubic formed
from their linear terms is exactly the product of the three active lines. -/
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

def base : ℕ → R K
  | 0 => W p x y z
  | 1 => L p x y z
  | _ => P p x y z

theorem identity :
    axis p^2*base p x y z 0 + M p x y z 0*(X 1)^2 -
      (axis p*X 1*base p x y z 1+L p x y z*(axis p*X 1)) =
      Star.cubic p x y z := by
  simp only [base,M,P,L,W,Star.cubic,Star.line,map_sub,map_add,map_mul,map_zero]
  ring

theorem at_base (j : ℕ) (hj : j ≤ degree 0 0) :
    Lift (origin p) (B p x y z) (D p x y z) (point p x y z t) 0 0
      (axis p^j*X 1^(degree 0 0-j)) (base p x y z j) := by
  change j ≤ 2 at hj
  interval_cases j
  · obtain ⟨a,b,c⟩ := W_through p x y z
    rw [pow_zero,one_mul]
    exact triangle_lift ((isHomogeneous_X K 1).pow 2) (hom_W _ _ _ _) a b c
  · obtain ⟨a,b,c⟩ := L_through p x y z
    rw [show degree 0 0-1 = 1 from rfl,pow_one,pow_one]
    exact triangle_lift (hom_U p) (hom_L _ _ _ _) a b c
  · obtain ⟨a,b,c⟩ := P_through p x y z
    rw [show degree 0 0-2 = 0 from rfl,pow_zero,mul_one]
    exact triangle_lift ((axis_hom p).pow 2) (hom_P _ _ _ _) a b c

def seed : Seed K 0 where
  a := fun _ => origin p
  b := fun _ => B p x y z
  c := fun _ => D p x y z
  d := point p x y z
  X := axis p
  Y := X 1
  L := fun _ => L p x y z
  M := M p x y z
  unit := unit x y z
  phi := Star.cubic p x y z
  base := fun i _ => base p x y z i
  left := Family.fixed _
  right := M_regular _ _ _ _
  regular := unit_regular _ _ _
  nonzero := by rw [unit_initial];exact neg_ne_zero.mpr one_ne_zero
  first := first p x y z
  second := second p x y z
  at_base j hj := ⟨Family.fixed _,Eventually.of_forall fun t => at_base p x y z t j hj⟩
  initial := by
    rw [pow_zero,mul_one,pow_one]
    exact identity p x y z

end Triangle

end
end EPI.Quartet.Conic
