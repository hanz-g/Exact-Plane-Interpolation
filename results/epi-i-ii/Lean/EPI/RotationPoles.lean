import EPI.RotationConstruct

/-! Nonintegrality for all four pole families, with no bound on the long scalar lift. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
theorem affine_strict {x y : ℝ} (h : 0 < Int.fract x) (j l : ℤ)
    (e : x = (j:ℝ)*y+l) : 0 < Int.fract y := by
  apply Int.fract_pos.mpr
  intro k
  apply h.ne'
  apply Int.fract_eq_zero_iff.mpr
  exact ⟨j*⌊y⌋+l,by push_cast; rwa [← k,eq_comm]⟩

namespace Problem

variable {r : Problem} {t : ℝ}

theorem Near.strict (w : r.Near t) (g : r.Free t) (μ : ℤ) :
    (w.family μ).Nonintegral := by
  intro i a
  obtain ⟨p,s⟩ := g i a
  constructor
  · apply affine_strict p (-2) (μ*r.n)
    change _ = _ * ((μ:ℝ)*r.n/2-r.σ t*((i:ℝ)-r.n/2))+_
    unfold diff
    push_cast
    ring
  intro j
  fin_cases j
  · apply affine_strict s 4 (-(r.n:ℤ)-2*r.ν)
    change _ = _ * ((r.n:ℝ)/4+r.ν/2+(t+r.σ t-1)*((i:ℝ)-r.n/2)/2)+_
    unfold diff
    push_cast
    ring
  · apply affine_strict s 4 ((r.n:ℤ)+2*r.ν)
    change _ = _ * (-((r.n:ℝ)/4+r.ν/2)+(t+r.σ t-1)*((i:ℝ)-r.n/2)/2)+_
    unfold diff
    push_cast
    ring
  apply affine_strict p (-2) ((9-μ)*r.n+2*i-r.n)
  change _ = _ * ((9-(μ:ℝ))*r.n/2+(1-r.σ t)*((i:ℝ)-r.n/2))+_
  unfold diff
  push_cast
  ring

theorem Near.coherent (w : r.Near t) (g : r.Free t) (μ : ℤ) :
    (w.family μ).Coherent := by
  have := w.narrow.size
  refine ⟨show 0 < r.a by omega,w.narrow.even,?_,rfl,rfl,rfl,w.strict g μ⟩
  rw [w.family_T]
  exact w.narrow.physical

end Problem

end
end EPI.Moment.Rotation
