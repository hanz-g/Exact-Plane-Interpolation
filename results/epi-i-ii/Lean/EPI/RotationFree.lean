import EPI.RotationProblem

/-! A single rational perturbation avoiding every integer pole, uniformly in the two scalar lifts. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open Filter Topology

namespace Problem

variable {r : Problem} {t : ℝ}

theorem Narrow.speed_pos (u : r.Narrow) : 0 < (r.z:ℝ) := by linarith only [u.speed]

theorem Narrow.Tpos (u : r.Narrow) : 0 < r.T := one_div_pos.mpr u.speed_pos

theorem Narrow.unit (u : r.Narrow) : r.T*(r.z:ℝ) = 1 := one_div_mul_cancel u.speed_pos.ne'

theorem Near.tpos (w : r.Near t) : 0 < t := by linarith only [w.ratio.1]

theorem Near.spos (w : r.Near t) : 0 < r.σ t := by linarith only [w.slope.1]

theorem Near.product (w : r.Near t) : t*(r.z:ℝ) < 1 := by
  apply (mul_lt_mul_iff_right₀ w.tpos).mp
  have := w.spos
  unfold σ at this
  linarith only [this]

theorem Near.Tgt (w : r.Near t) : t < r.T :=
  (lt_div_iff₀ w.narrow.speed_pos).mpr w.product

theorem Near.motion (w : r.Near t) :
    r.σ t < r.σ r.base ∧ r.base + r.σ r.base < t + r.σ t := by
  have h : 1 < (t+r.base)*r.z := by
    have u : 3 < t+r.base := by linarith only [w.ratio.1,w.narrow.ratio.1]
    nlinarith only [mul_pos (sub_pos.mpr u) (sub_pos.mpr w.narrow.speed),u,w.narrow.speed]
  have k : (t+r.base)*r.z < 2 := by
    linarith only [w.product,mul_lt_mul_of_pos_right w.change w.narrow.speed_pos]
  unfold σ
  constructor
  · linarith only [mul_pos (sub_pos.mpr w.change) (sub_pos.mpr h)]
  linarith only [mul_pos (sub_pos.mpr w.change) (sub_pos.mpr k)]

/-- Move the two slope expressions in opposite directions. Odd n rules out a
stationary column. The same punctured interval therefore works for all lifts. -/
theorem Narrow.rational (u : r.Narrow) {η : ℝ} (b : 0 < η) :
    ∃ t : ℚ, r.Near t ∧ r.Free t ∧ r.base < (t:ℝ) ∧ (t:ℝ) < r.base+η := by
  have f : ∀ᶠ y in 𝓝 r.base, ∀ i : Fin r.a, r.Near y →
      0 < Int.fract (r.diff i * r.σ y) ∧ 0 < Int.fract (r.diff i * (y+r.σ y-1)) := by
    apply eventually_all.mpr
    intro i
    have g := strict_near (f:=fun x => r.diff i * r.σ x) (x:=r.base) (by unfold σ; fun_prop)
    have h := strict_near (f:=fun x => r.diff i * (x+r.σ x-1)) (x:=r.base) (by unfold σ; fun_prop)
    filter_upwards [g,h] with y v s w
    exact ⟨v (fun e => w.motion.1.ne (mul_left_cancel₀ (u.nz i) e)),
      s (fun e => (sub_lt_sub_right w.motion.2 1).ne' (mul_left_cancel₀ (u.nz i) e))⟩
  obtain ⟨t,l,h,v,p⟩ := rat_after (u.continuous.and f) b
  exact ⟨t,v l,fun i w => p ⟨i,w⟩ (v l),l,h⟩

end Problem

end
end EPI.Moment.Rotation
