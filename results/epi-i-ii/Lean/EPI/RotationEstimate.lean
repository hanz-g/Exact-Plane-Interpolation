import EPI.RotationConcatenate
import EPI.RotationProfile

/-! A short block of either adjacent length suffices. Select its length by the sign of the discrepancy term and whether the last integer fits. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

namespace Profile

variable {u : Profile} {k : ℕ}

theorem estimate (e : 0.38+u.σ ≤ u.ω) (l : 16 ≤ k)
    (b : u.v ≤ (k:ℝ)+1) (c t : ℝ) (r : t ≤ 1) :
    k*(t-0.26)+2/u.τ ≤ (hits k c u.ω t:ℝ) := by
  have z := (div_le_iff₀ u.spos).mp b
  have p : 1/((k:ℝ)+1) ≤ u.σ := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [z]
  have y : 2/u.τ ≤ 0.845 := by
    rw [div_le_iff₀ u.pos]
    linarith only [u.ratio.1]
  have g := ShortGrid.any_length u.turn.1 u.turn.2 l (by linarith only [e,p]) c t r
  push_cast at g
  linarith only [g,y]

theorem length_choice (u : Profile) (H : ℝ) {t : ℝ} (r : t ≤ 1) :
    ∃ k : ℕ, 16 ≤ k ∧ u.v ≤ (k:ℝ)+1 ∧ ⌈H⌉+k ≤ ⌈H+u.v⌉ ∧
      u.v*(t-0.26) ≤ k*(t-0.26)+(⌈H⌉:ℝ)-H := by
  let m := ⌊u.v⌋₊
  have a : 16 ≤ m := Nat.le_floor (by push_cast; exact u.long)
  have l : (m:ℝ) ≤ u.v := Nat.floor_le (by linarith only [u.long])
  have s : u.v < m+1 := Nat.lt_floor_add_one _
  have z : ⌈H⌉+m ≤ ⌈H+u.v⌉ := by
    rw [← Int.ceil_add_natCast]
    exact Int.ceil_mono (by linarith)
  have h := Int.le_ceil H
  by_cases q : t ≤ 0.26
  · exact ⟨m,a,s.le,z,by nlinarith only [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr l),h]⟩
  by_cases i : (⌈H⌉:ℝ)+m < H+u.v
  · refine ⟨m+1,by omega,?_,?_,?_⟩
    · push_cast; linarith
    · have w : ⌈H⌉+m < ⌈H+u.v⌉ := by rw [Int.lt_ceil,Int.cast_add,Int.cast_natCast]; exact i
      omega
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr (lt_of_not_ge q).le) (sub_nonneg.mpr s.le),h]
  have y := mul_le_mul_of_nonneg_right (show t-0.26 ≤ 1 by linarith) (sub_nonneg.mpr l)
  refine ⟨m,a,s.le,z,?_⟩
  linarith only [y,le_of_not_gt i]

end Profile

end
end EPI.Moment.Rotation
