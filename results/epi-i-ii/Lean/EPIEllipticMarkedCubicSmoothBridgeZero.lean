import EPIEllipticMarkedCubicBridgeLinearSections

/-! A nonzero section has a unique simple zero away from the seam. The coordinate is insensitive to the choice of section. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable (a : Bool → K)

def rootPoint : K := -(a false / a true)

theorem bridge_coefficient_ne {v : LinearMap.ker (jump a)} (u : v ≠ 0) :
    v.val.2 ≠ 0 :=
  (map_ne_zero_iff (bridgeEval a) (bridgeEval a).injective).mpr u

variable {a} (ha : ∀ b, a b ≠ 0)
include ha

theorem root_nonzero : rootPoint a ≠ 0 := neg_ne_zero.mpr (div_ne_zero (ha false) (ha true))

theorem bridge_ends {v : LinearMap.ker (jump a)} (u : v ≠ 0) (b : Bool) :
    endpoint v.val.1 b ≠ 0 := by
  rw [(mem_jump a).mp v.property b]
  exact mul_ne_zero (bridge_coefficient_ne a u) (ha b)

theorem bridge_factor (v : LinearMap.ker (jump a)) (x y : K) :
    linearValue v.val.1 x y = endpoint v.val.1 true * (x - rootPoint a * y) := by
  rw [linear_by_ends,(mem_jump a).mp v.property false,(mem_jump a).mp v.property true,rootPoint]
  have := ha true
  field_simp
  ring

theorem bridge_zero_iff {v : LinearMap.ker (jump a)} (u : v ≠ 0) (x : K) :
    linearValue v.val.1 x 1 = 0 ↔ x = rootPoint a := by
  rw [bridge_factor ha,mul_one,mul_eq_zero,or_iff_right (bridge_ends ha u true),sub_eq_zero]

end
end EPI.Elliptic.MarkedCubic
