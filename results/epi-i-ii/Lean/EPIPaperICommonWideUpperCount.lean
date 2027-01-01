import EPIPaperICommonWideAlignedCut

/-! The upper count at every level, including both possible short characters -/

namespace EPI.Moment.Rotation.Wide
noncomputable section
set_option autoImplicit false
open Finset
open ShortGrid
universe u
open Filter Topology


section
/-! A congruence forces sufficient angular room when less than a full period remains -/
namespace Frame

variable {u : Frame} {β : ℝ} {j : ℤ} {a : ℕ}

theorem extra_room (e : u.Ends a) (p : 0 ≤ β) (t : u.left j < 0) :
    let W := ((j:ℝ)-β)/u.σ
    3 < a-W ∧ (a-W < u.v → u.ω ≤ u.D + u.endBonus a) := by
  intro W
  have h : u.σ * ((a:ℝ)-W) = u.D + u.endBonus a + β - u.left j - u.excess a := by
    unfold W
    rw [mul_sub,mul_div_cancel₀ _ u.spos.ne']
    unfold left endBonus excess
    ring
  constructor
  · apply (mul_lt_mul_iff_right₀ u.spos).mp
    linarith only [h,e.lower,e.drift,u.level.1,u.slope.2,t,p]
  intro b
  obtain ⟨z,g⟩ := e.residue
  have v : u.left j + (u.D + u.endBonus a) - u.ω = ((z+j:ℤ):ℝ) := by
    unfold left
    push_cast
    linarith only [g]
  have y := mul_lt_mul_of_pos_left b u.spos
  rw [u.cancel] at y
  have r : (-1:ℝ) < ↑(z+j) := by
    linarith only [v,h,p,e.drift,e.lower,y,u.level.1,u.spos,u.turn.2]
  have q : -1 < z+j := by exact_mod_cast r
  linarith only [t,v,Int.cast_nonneg (R:=ℝ) (show 0 ≤ z+j by omega)]

theorem after_cut (e : u.Ends a) (p : 0 ≤ β) (t : u.left j < 0) :
    let W := ((j:ℝ)-β)/u.σ
    ∃ i : ℤ, W ≤ i ∧ (i:ℝ) < W+u.v ∧ (i:ℝ) < a ∧ arc u.c u.ω i ≤ u.D + u.endBonus a := by
  intro W
  obtain ⟨d,h⟩ := extra_room e p t
  rcases le_or_gt u.v (a-W) with b|b
  · obtain ⟨i,l,r,f⟩ := period_pass u W
    exact ⟨i,l,r,by linarith,f.trans (le_add_of_nonneg_right e.lower)⟩
  obtain ⟨i,l,r,f⟩ := three_pass u W
  exact ⟨i,l,by linarith only [r,u.long],by linarith only [r,d],f.trans (h b)⟩

end Frame
end

section
/-! A single right threshold comparison before and just past the cutoff -/
namespace Frame

open EPI.Moment.Rotation.Profile (prefix_iff prefix_card)
variable {u : Frame} {β : ℝ} {j i : ℤ} {a : ℕ} {s : Finset ℤ}

theorem right_threshold (u : Frame) (j : ℤ) (β : ℝ) (b : (i:ℝ) < a) :
    u.D + u.endBonus a + j - ⌊β+u.σ*i⌋ ≤
      u.D+(j-β)+Int.fract (β+u.σ*i)-u.ρ*(i-u.d) := by
  have l := mul_nonneg (sub_nonneg.mpr u.steep.le) (sub_nonneg.mpr b.le)
  unfold Int.fract endBonus
  linarith only [l]

theorem prefix_right (e : u.Ends a) (b : i < (a:ℤ)) (w : (i:ℝ) < (j-β)/u.σ) :
    arc u.c u.ω i ≤ u.D+(j-β)+Int.fract (β+u.σ*i)-u.ρ*(i-u.d) := by
  rw [lt_div_iff₀ u.spos] at w
  have p : ⌊β+u.σ*i⌋ < j := Int.floor_lt.mpr (by linarith only [w])
  have q : (⌊β+u.σ*i⌋:ℝ)+1 ≤ j := by exact_mod_cast (show ⌊β+u.σ*i⌋+1 ≤ j by omega)
  apply le_trans _ (u.right_threshold j β (a:=a) (by exact_mod_cast b))
  have z : arc u.c u.ω i < 1 := Int.fract_lt_one _
  linarith only [q,z,e.lower,u.level.1,u.spos]

theorem successor_hit (e : u.Ends a) (p : 0 ≤ β) (t : u.left j < 0)
    (w : β - u.τ ≤ u.left j) (g : β < j)
    (z : u.Covers a β (j-β) s) :
    ∃ i ∈ s, i ∉ Profile.initial a ((j-β)/u.σ) := by
  obtain ⟨i,l,r,b,h⟩ := after_cut e p t
  have v : 0 < (i:ℝ) := lt_of_lt_of_le (div_pos (sub_pos.mpr g) u.spos) l
  have y : 0 < i := by exact_mod_cast v
  refine ⟨i,z i y.le (by exact_mod_cast b) ⟨left_positive e w (by exact_mod_cast
    (show 1 ≤ i by omega)),?_⟩,fun k => (not_lt.mpr l) (prefix_iff.mp k).2.2⟩
  rw [Frame.v,← add_div,lt_div_iff₀ u.spos] at r
  have x : ⌊β+u.σ*i⌋ < j+1 := Int.floor_lt.mpr (by push_cast; linarith only [r])
  have f : (⌊β+u.σ*i⌋:ℝ) ≤ j := by exact_mod_cast (show ⌊β+u.σ*i⌋ ≤ j by omega)
  exact le_trans (by linarith only [h,f]) (u.right_threshold j β b)

end Frame
end

section
/-! All signed levels for either short character, up to the enlarged upper endpoint -/
namespace Frame

open EPI.Moment.Rotation.Profile (prefix_iff prefix_card)
variable {u : Frame} {β : ℝ} {j i : ℤ} {a : ℕ} {s : Finset ℤ}

theorem both_inside (e : u.Ends a) (r : u.left j < β-u.τ) :
    0 ≤ u.X (j-β) ∧ u.Y (j-β) ≤ a := by
  unfold left at r
  constructor
  · rw [X,L,← mul_nonneg_iff_of_pos_left u.pos,mul_sub,mul_sub,
      mul_div_cancel₀ _ u.pos.ne',mul_div_cancel₀ _ u.pos.ne']
    linarith only [r,u.pos]
  rw [Y,U,← mul_le_mul_iff_right₀ u.rpos,mul_add,mul_add,
    mul_div_cancel₀ _ u.rpos.ne',mul_div_cancel₀ _ u.rpos.ne']
  have t := e.drift
  unfold excess at t
  linarith only [t,r,u.ratio]

theorem upper (e : u.Ends a) (p : 0 ≤ β) (b : β < 1)
    (z : u.Covers a β (j-β) s) : #(Profile.initial a ((j-β)/u.σ)) ≤ #s := by
  rcases le_or_gt (j:ℝ) β with h|h
  · apply card_le_card
    intro i t
    obtain ⟨l,_,r⟩ := prefix_iff.mp t
    exact False.elim ((not_lt.mpr (le_trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) u.spos.le) (Int.cast_nonneg l))) r)
  rcases lt_or_ge (u.left j) (β-u.τ) with y|y
  · exact interior_count e (both_inside e y).1 (both_inside e y).2 z
  have v (i : ℤ) (k : i ∈ Profile.initial a ((j-β)/u.σ)) (w : i ≠ 0) : i ∈ s := by
    obtain ⟨l,g,r⟩ := prefix_iff.mp k
    exact z i l g ⟨left_positive e y (by exact_mod_cast (show 1 ≤ i by omega)),prefix_right e g r⟩
  rcases le_or_gt 0 (u.left j) with t|t
  · apply card_le_card
    intro i k
    by_cases q : i = 0
    · subst i
      obtain ⟨l,g,r⟩ := prefix_iff.mp k
      refine z 0 l g ⟨left_test e ?_,prefix_right e g r⟩
      rw [Int.cast_zero,mul_zero,add_zero,Int.fract_eq_self.mpr ⟨p,b⟩,sub_zero]
      unfold left at t
      linarith only [t]
    exact v i k q
  obtain ⟨i,a₁,a₂⟩ := successor_hit e p t y h z
  have m : Profile.initial a ((j-β)/u.σ) ⊂ insert 0 s := by
    constructor
    · intro l k
      exact mem_insert.mpr (or_iff_not_imp_left.mpr (v l k))
    · exact fun r => a₂ (r (mem_insert_of_mem a₁))
  have := card_lt_card m
  have := card_insert_le 0 s
  omega

end Frame
end

end
end EPI.Moment.Rotation.Wide
