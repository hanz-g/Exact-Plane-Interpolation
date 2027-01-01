import EPI.RotationPhase

/-! Endpoint control is automatic for both homogeneous lifts. The fractional part of the intercept stays strictly away from its jump. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
namespace Problem

variable {r : Problem} {t : ℝ}

theorem Near.first (w : r.Near t) :
    Int.fract (r.D t-t*r.d) = arc w.profile.c w.profile.ω 0 := by
  have u : r.D t-t*r.d = w.profile.c + ((r.e+4*r.n-1:ℤ):ℝ) := by
    simp only [profile,D,δ]
    push_cast
    ring
  rw [u,Int.fract_add_intCast,arc,Int.cast_zero,mul_zero,add_zero]

theorem Near.origin (w : r.Near t) :
    Int.fract (r.D t-t*r.d) = t-r.δ t-r.ε t-1.5 := by
  have h : r.D t-t*r.d = t-r.δ t-r.ε t-1.5 + ((1-(r.b:ℤ)+2*r.e+9*r.n:ℤ):ℝ) := by
    have p := w.narrow.phase t
    unfold small at p
    unfold D
    push_cast
    linarith only [p]
  rw [h,Int.fract_add_intCast,Int.fract_eq_self]
  constructor <;> linarith only [w.ratio.1,w.ratio.2,w.loss.1,w.loss.2,w.drift.1,w.drift.2]

theorem Near.drift_split (w : r.Near t) :
    t*r.d+(r.T-t)*r.d-(r.T-t)*r.a = r.ε t := by
  unfold ε
  linarith only [w.narrow.physical]

theorem Near.ends (w : r.Near t) {β : ℝ} (l : r.small t ≤ β) (b : β < 1) :
    w.profile.Ends r.a β := by
  refine ⟨⟨by linarith only [w.small_range.1,l],b⟩,w.first,?_,?_,?_⟩
  · change 0 ≤ (r.T-t)*r.d + (r.σ t-(r.T-t))*r.a
    linarith only [w.excess.2,w.drift_split]
  · change Int.fract (r.D t-t*r.d)+t*r.d+(r.T-t)*r.d-(r.T-t)*r.a ≤ β
    rw [w.origin]
    linarith only [w.drift_split,w.ratio.2,w.loss.1,l,w.small_range.1]
  change 0.38+r.σ t ≤ t+r.σ t-2
  linarith only [w.ratio.1]

end Problem

end
end EPI.Moment.Rotation
