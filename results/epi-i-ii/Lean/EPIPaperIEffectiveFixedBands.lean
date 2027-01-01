import EPIPaperICommonAbsoluteMark

/-! Three intervals of integral representatives for the absolute strip -/
namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u

namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}

inductive Zone
  | left | middle | right
  deriving DecidableEq

def Zone.bottom : Zone → ℤ
  | .left => 18
  | .middle => 0
  | .right => -38

def Zone.top : Zone → ℤ
  | .left => 55
  | .middle => 37
  | .right => -13

def Zone.allows (a : Zone) (M t : ℝ) : Prop :=
  match a with
  | .left => -0.000370*M-58 ≤ t ∧ t ≤ -0.000350*M
  | .middle => -0.000350*M ≤ t ∧ t ≤ 0.000095*M
  | .right => 0.000095*M ≤ t ∧ t ≤ 0.000392*M

structure Base (a : Zone) (g : Strip) : Prop where
  scale : 158000 ≤ g.M
  degree : 3.16227766016*g.M ≤ g.d ∧ g.d ≤ 3.16227766017*g.M+0.0816
  mark : a.allows g.M g.t
  bounds : -0.304*g.M ≤ g.A ∧ g.A ≤ 0.0016*g.M

def grade (M d : ℝ) := (d^2-10*M^2+3*d-10*M)/2

theorem grade_bounds (h : 158000 ≤ M) (l : r*M ≤ d) (u : d-r*M ≤ 0.0816) :
    -0.2567*M ≤ grade M d ∧ grade M d ≤ 0.0016*M := by
  have p : 0 ≤ M := by linarith only [h]
  have y := mul_nonneg root_pos.le p
  have a := pow_le_pow_left₀ y l 2
  have b := pow_le_pow_left₀ (y.trans l) (show d ≤ r*M+0.0816 by linarith only [u]) 2
  have z : r^2*M^2 = 10*M^2 := by rw [square]
  have k := mul_le_mul_of_nonneg_right root_bounds.1.le p
  have w := mul_le_mul_of_nonneg_right root_bounds.2.le p
  unfold grade
  constructor <;> linarith only [h,l,u,a,b,z,k,w]

end Absolute

end
end EPI.Mixed.Effective
