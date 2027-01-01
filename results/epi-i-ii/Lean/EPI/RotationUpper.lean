import EPI.RotationDirect

/-! All upper levels follow from one split at the real threshold of column zero. At negative thresholds the rotation block fits. At the other levels use the indices directly. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

namespace Profile

variable {u : Profile} {a : ℕ} {β : ℝ} {s : Finset ℤ} {j : ℤ}

theorem inside (e : u.Ends a β) (p : u.D+j-u.τ*u.d < 0) :
    0 ≤ u.X (j-β) ∧ u.Y (j-β) ≤ a := by
  have r := Int.fract_add_intCast (u.D-u.τ*u.d) j
  rw [show u.D-u.τ*u.d+j = u.D+j-u.τ*u.d by ring,Int.fract] at r
  have m : (⌊u.D+j-u.τ*u.d⌋:ℝ)+1 ≤ 0 := by
    have h : ⌊u.D+j-u.τ*u.d⌋ < 0 := Int.floor_lt.mpr (by simpa using p)
    exact_mod_cast (show ⌊u.D+j-u.τ*u.d⌋+1 ≤ 0 by omega)
  constructor
  · rw [X,L,← mul_nonneg_iff_of_pos_left u.pos,mul_add,mul_sub,
      mul_div_cancel₀ _ u.pos.ne',mul_div_cancel₀ _ u.pos.ne']
    linarith only [p,e.phase.1]
  rw [Y,U,← mul_le_mul_iff_right₀ u.rpos,mul_add,mul_add,
    mul_div_cancel₀ _ u.rpos.ne',mul_div_cancel₀ _ u.rpos.ne']
  linarith only [m,r,e.room]

theorem upper (e : u.Ends a β) (z : u.Covers a β (j-β) s) :
    #(initial a ((j-β)/u.σ)) ≤ #s := by
  rcases le_or_gt 0 (u.D+j-u.τ*u.d) with v|v
  · exact direct e v z
  obtain ⟨p,q⟩ := inside e v
  exact interior_count e.turn p q z

end Profile

end
end EPI.Moment.Rotation
