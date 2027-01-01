import EPI.RotationInterior

/-! At every height where the first left threshold is nonnegative, each required index passes individually. The integer at h = 0 is handled by its exact fractional part. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

namespace Profile

/-- The real period at the first column controls the transition to the interior.
The quantity τ d + ρ d - ρ a is exactly τ a - b on the chosen profile. -/
structure Ends (u : Profile) (a : ℕ) (β : ℝ) : Prop where
  phase : 0 ≤ β ∧ β < 1
  first : Int.fract (u.D-u.τ*u.d) = arc u.c u.ω 0
  lower : 0 ≤ u.ρ*u.d + (u.σ-u.ρ)*a
  room : Int.fract (u.D-u.τ*u.d) + u.τ*u.d + u.ρ*u.d - u.ρ*a ≤ β
  turn : 0.38+u.σ ≤ u.ω

variable {u : Profile} {a : ℕ} {β : ℝ} {s : Finset ℤ} {i j : ℤ}

theorem right_hit (e : u.Ends a β) (b : i < (a:ℤ)) (w : u.σ*i < j-β) :
    arc u.c u.ω i ≤ u.D+(j-β)+Int.fract (β+u.σ*i)-u.ρ*(i-u.d) := by
  have p : ⌊β+u.σ*i⌋ < j := Int.floor_lt.mpr (by linarith only [w])
  have q : (⌊β+u.σ*i⌋:ℝ)+1 ≤ j := by exact_mod_cast (show ⌊β+u.σ*i⌋+1 ≤ j by omega)
  have h : (i:ℝ) < a := by exact_mod_cast b
  have l := mul_nonneg (sub_nonneg.mpr u.steep.le) (sub_nonneg.mpr h.le)
  have z : arc u.c u.ω i < 1 := Int.fract_lt_one _
  unfold Int.fract
  linarith only [q,l,z,e.lower,u.low]

theorem left_hit (e : u.Ends a β) (b : 0 ≤ i) (w : 0 ≤ u.D+j-u.τ*u.d) :
    arc u.c u.ω i ≤ u.D+(j-β)+Int.fract (β+u.σ*i)-u.τ*(u.d-i) := by
  rcases eq_or_lt_of_le b with h|h
  · subst i
    rw [Int.cast_zero,mul_zero,add_zero,Int.fract_eq_self.mpr e.phase,sub_zero,← e.first]
    have k := Int.floor_nonneg.mpr w
    have r := Int.fract_add_intCast (u.D-u.τ*u.d) j
    rw [show u.D-u.τ*u.d+j = u.D+j-u.τ*u.d by ring] at r
    rw [← r,Int.fract]
    linarith only [Int.cast_nonneg (R:=ℝ) k]
  have t : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have x : arc u.c u.ω i < 1 := Int.fract_lt_one _
  linarith only [x,mul_le_mul_of_nonneg_left t u.pos.le,u.ratio.1,
    Int.fract_nonneg (β+u.σ*i),w,e.phase.2]

theorem direct (e : u.Ends a β) (p : 0 ≤ u.D+j-u.τ*u.d)
    (z : u.Covers a β (j-β) s) : #(initial a ((j-β)/u.σ)) ≤ #s := by
  apply card_le_card
  intro i h
  obtain ⟨l,b,w⟩ := prefix_iff.mp h
  rw [lt_div_iff₀ u.spos] at w
  exact z i l b ⟨left_hit e l p,right_hit e b (by linarith only [w])⟩

end Profile

end
end EPI.Moment.Rotation
