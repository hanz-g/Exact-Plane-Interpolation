import EPIPaperIRayAffine

/-! A smooth small root through a transverse intersection, including the case of an isotropic direction. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pencil
variable (F : Pencil V) {p : V × ℝ} {u w : V} {a t : ℝ}

def disc (w : V) := (F.J F.L w)^2 - F.sq F.L * F.sq w

def normal (u w : V) := F.disc w / (F.J F.L u)^2

def divisor (u w : V) := F.J F.L w + F.J F.L u * Real.sqrt (F.normal u w)

def delta (u w : V) := -F.sq w / F.divisor u w

theorem smooth_normal (u : V) : ContDiff ℝ ∞ (F.normal u) := by
  unfold normal disc
  exact (((F.J F.L).contDiff.pow 2).sub
    (contDiff_const.mul F.smooth_sq)).div_const _

theorem normal_at (h : F.sq u = 0) (e : F.J F.L u ≠ 0) : F.normal u u = 1 := by
  rw [normal,disc,h,mul_zero,sub_zero,div_self (pow_ne_zero _ e)]

theorem divisor_at (h : F.sq u = 0) (e : F.J F.L u ≠ 0) : F.divisor u u ≠ 0 := by
  rw [divisor,F.normal_at h e,Real.sqrt_one,mul_one,← two_mul]
  exact mul_ne_zero two_ne_zero e

theorem delta_at (h : F.sq u = 0) : F.delta u u = 0 := by
  rw [delta,h,neg_zero,zero_div]

theorem smooth_divisor (h : F.sq u = 0) (e : F.J F.L u ≠ 0) :
    ContDiffAt ℝ ∞ (F.divisor u) u := by
  have v : F.normal u u ≠ 0 := by rw [F.normal_at h e];exact one_ne_zero
  unfold divisor
  simp only [Real.sqrt_eq_rpow]
  exact (F.J F.L).contDiff.contDiffAt.add (contDiffAt_const.mul
    ((F.smooth_normal u).contDiffAt.rpow_const_of_ne v))

theorem smooth_delta (h : F.sq u = 0) (e : F.J F.L u ≠ 0) :
    ContDiffAt ℝ ∞ (F.delta u) u := by
  exact F.smooth_sq.contDiffAt.neg.div (F.smooth_divisor h e) (F.divisor_at h e)

end Pencil

end
end EPI.RayPair
