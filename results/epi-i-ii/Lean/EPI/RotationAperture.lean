import EPI.RotationProfile

/-! A passing index is confined to an open interval and satisfies the affine bound on its right branch. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

namespace Profile

variable {u : Profile} {x y : ℝ} {i : ℤ}

theorem bound {C β A : ℝ} (g : u.hit C β A i) :
    u.τ*(u.d-i) < C + A + 1 ∧ u.ρ*(i-u.d) < C + A + 1 := by
  have a : 0 ≤ arc u.c u.ω i := Int.fract_nonneg _
  have b := Int.fract_lt_one (β+u.σ*i)
  constructor <;> linarith only [g.1,g.2,a,b]

theorem around {C β A : ℝ} (g : u.hit C β A i) :
    u.d-(C+A+1)/u.τ < i ∧ (i:ℝ) < u.d+(C+A+1)/u.ρ := by
  constructor
  · rw [sub_lt_comm,lt_div_iff₀ u.pos]
    linarith only [(bound g).1]
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ u.rpos]
  linarith only [(bound g).2]

theorem extra {β A : ℝ} (g : u.hit (u.D-1) β A i) :
    0 < u.D+A := by
  have := bound g
  rcases le_total (i:ℝ) u.d with h|h
  · have t := mul_nonneg u.pos.le (sub_nonneg.mpr h)
    linarith only [t,this.1]
  have t := mul_nonneg u.rpos.le (sub_nonneg.mpr h)
  linarith only [t,this.2]

theorem width (u : Profile) (r : ℝ) : (u.d+r/u.ρ)-(u.d-r/u.τ) = r/u.σ := u.length r

theorem at_last {C β A : ℝ} (g : u.hit C β A i) :
    arc u.c u.ω i ≤ C - u.ρ*(i-u.U A) + Int.fract (β+u.σ*i) := by
  rw [U,sub_add_eq_sub_sub,mul_sub,mul_div_cancel₀ _ u.rpos.ne']
  linarith only [g.2]

theorem at_first {C β A : ℝ} (g : u.hit C β A i) :
    u.L A-(C+1)/u.τ < i := by
  have f := (around g).1
  rw [L,sub_sub,← add_div]
  rwa [show A+(C+1) = C+A+1 by ring]

end Profile

end
end EPI.Moment.Rotation
