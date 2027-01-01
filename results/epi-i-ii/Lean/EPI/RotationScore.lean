import EPI.RotationSlice

/-! Concatenate arbitrary rotations by translating the initial phase of the second block. No dependence on the position of a boundary hit. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
/-- A surplus in thousandths over the linear estimate. This convention
makes the constants additive under concatenation. -/
def Score (w : ℝ) (k : ℕ) (s : ℤ) := ∀ c t : ℝ, t ≤ 1 →
  (k:ℝ)*(t-0.26)+(s:ℝ)/1000 ≤ (hits k c w t:ℝ)

variable {w : ℝ} {k n : ℕ} {s r : ℤ}

theorem hits_split (k n : ℕ) (c w t : ℝ) :
    hits (k+n) c w t = hits k c w t+hits n (c+w*k) w t := by
  unfold hits
  simp only [card_filter]
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_add,mul_add,← add_assoc]

theorem Score.add (x : Score w k s) (y : Score w n r) : Score w (k+n) (s+r) := by
  intro c t p
  rw [hits_split]
  push_cast
  linarith only [x c t p,y (c+w*k) t p]

theorem Score.weaken (x : Score w k s) (p : r ≤ s) : Score w k r := by
  intro c t b
  linarith only [x c t b,(Int.cast_le (R:=ℝ)).mpr p]

theorem Score.empty (w : ℝ) : Score w 0 0 := by
  intro c t _
  simp [hits]

theorem Score.one (w : ℝ) : Score w 1 (-740) := by
  intro c t p
  have h := Nat.cast_nonneg (α:=ℝ) (hits 1 c w t)
  push_cast
  linarith only [p,h]

theorem Score.spread (p : 0 < k) (y : Spread k w (0.26*k-(s:ℝ)/1000-1)) :
    Score w k s := by
  intro c t a
  have z : 0 ≤ (0.26*k-(s:ℝ)/1000-1) := by
    obtain ⟨_,_,_,_,h⟩ := y
    have := h 0 p
    linarith only [this.1,this.2]
  linarith only [y.bound p z c t a]

end
end EPI.Moment.Rotation
