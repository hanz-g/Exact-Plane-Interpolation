import EPIPaperICommonWideCriticalLength

/-! One half-turn choice for every signed lower level and arbitrary short phase -/

namespace EPI.Moment.Rotation.Wide
noncomputable section
set_option autoImplicit false
open Finset
open ShortGrid
universe u
open Filter Topology


section
/-! A hit at level zero determines a single integer and a nonnegative excess -/
namespace Frame

variable {u : Frame} {β : ℝ} {i : ℤ}

def Close (u : Frame) (β : ℝ) (k : ℤ) : Prop :=
  0 < u.D-β ∧ 0 ≤ u.D+u.σ*u.d-k ∧ u.D+u.σ*u.d-k ≤ 1.0282*(u.D-β)

theorem close (g : u.hit (u.D-1) β (-β) i) :
    ∃ k, u.Close β k := by
  have p : 0 ≤ arc u.c u.ω i := Int.fract_nonneg _
  have h : 0 < u.D-β := by linarith only [extra g]
  let k := ⌊β+u.σ*i⌋+1
  refine ⟨k,h,?_⟩
  have a : u.D+u.σ*u.d-k = u.D-β+ Int.fract (β+u.σ*i)-1+u.σ*(u.d-i) := by
    unfold Int.fract k
    push_cast
    ring
  rw [a]
  constructor
  · rcases le_total u.d (i:ℝ) with w|w
    · have c := mul_nonneg (sub_nonneg.mpr u.steep.le) (sub_nonneg.mpr w)
      linarith only [g.2,p,c]
    · have c := mul_nonneg (add_nonneg u.pos.le u.spos.le) (sub_nonneg.mpr w)
      linarith only [g.1,p,c]
  have e : u.d-i < (u.D-β)/u.τ := by
    rw [lt_div_iff₀ u.pos]
    linarith only [(bound g).1]
  have y := mul_le_mul_of_nonneg_left e.le u.spos.le
  rw [← mul_div_assoc,mul_comm u.σ (u.D-β), mul_div_assoc] at y
  have z := mul_le_mul_of_nonneg_left u.ratio_bound h.le
  linarith only [y,z,Int.fract_lt_one (β+u.σ*i)]

end Frame
end

section
/-! All hits after the half turn lie in one short arc and one real interval -/
namespace Frame

variable {u : Frame} {β : ℝ} {i k : ℤ} {s : Finset ℤ}

theorem switched_arc (r : u.Common) (b : 0 ≤ β) (g : u.Close β k)
    (z : u.hit (u.D-1) (β+1/2) (1/2-β) i) :
    let f := u.D+u.σ*u.d-k
    arc u.c u.ω i ≤ f ∧
    u.d-f/(u.τ+u.σ) ≤ i ∧ (i:ℝ) < (k+1/2-β)/u.σ := by
  intro f
  have t : u.d-i ≤ 1 := by
    by_contra! h
    have l := mul_le_mul_of_nonneg_left h.le u.pos.le
    linarith only [l,u.ratio,(bound z).1,r.small,b]
  have p := mul_le_mul_of_nonneg_left t u.spos.le
  have w : (k:ℝ) ≤ β+1/2+u.σ*i := by
    linarith only [g.2.1,p,b,u.slope.2,r.small]
  let j := ⌊β+1/2+u.σ*i⌋
  have h : k ≤ j := Int.le_floor.mpr w
  have a : (k:ℝ) ≤ j := by exact_mod_cast h
  have v : 0 ≤ arc u.c u.ω i := Int.fract_nonneg _
  have d : arc u.c u.ω i + j ≤ u.D+u.σ*u.d := by
    unfold hit Int.fract at z
    unfold j
    rcases le_total (i:ℝ) u.d with y|y
    · have c := mul_nonneg (add_nonneg u.pos.le u.spos.le) (sub_nonneg.mpr y)
      linarith only [z.1,c]
    · have c := mul_nonneg (sub_nonneg.mpr u.steep.le) (sub_nonneg.mpr y)
      linarith only [z.2,c]
  refine ⟨by unfold f; linarith only [a,d],?_,?_⟩
  · rw [sub_le_comm,le_div_iff₀ (add_pos u.pos u.spos)]
    unfold hit Int.fract at z
    unfold f
    unfold j at a
    linarith only [z.1,v,a]
  have n : j ≤ k := by
    by_contra! m
    have e : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
    linarith only [v,d,e,g.2.2,r.small,b]
  have q : (j:ℝ) ≤ k := by exact_mod_cast n
  rw [lt_div_iff₀ u.spos]
  linarith only [q,show β+1/2+u.σ*i < (j:ℝ)+1 from Int.lt_floor_add_one _]

end Frame
end

section
/-! A linear upper bound for the excess length replaces the variable ratio -/
namespace Frame

variable {u : Frame} {β : ℝ} {i k : ℤ} {s : Finset ℤ}

theorem switched_size (r : u.Common) (l : 0 ≤ β) (g : u.Close β k)
    (z : ∀ i ∈ s, u.hit (u.D-1) (β+1/2) (1/2-β) i) :
    (#s:ℤ) ≤ ⌈(1/2-β)/u.σ⌉ := by
  let f := u.D + u.σ*u.d - k
  let B := u.D - 0.972*f
  have a : β < B := by unfold B f; linarith only [g.1,g.2.2]
  have x := fun i h => switched_arc r l g (z i h)
  refine switched_count (A:=1/2-β) (B:=B)
    (show Windowed s u.c u.ω f from fun i h => (x i h).1)
    (show Inside s (u.d-f/(u.τ+u.σ)) ((k+1/2-β)/u.σ) from fun i h => (x i h).2)
    ?_ (by linarith only [a]) (l.trans a.le) g.2.1 u.spos u.slope.2 u.turn.1 u.turn.2 ?_
  · have y : u.σ/(u.τ+u.σ) ≤ 0.028 := by
      rw [div_le_iff₀ (add_pos u.pos u.spos)]
      linarith only [u.slope.2,u.ratio]
    rw [mul_sub,mul_div_cancel₀ _ u.spos.ne',mul_sub,← mul_div_assoc,mul_comm u.σ f,mul_div_assoc]
    have h := mul_le_mul_of_nonneg_left y (show 0 ≤ f from g.2.1)
    unfold B f at *
    linarith only [h]
  · unfold B
    unfold Common at r
    linarith only [r]

end Frame
end

section
/-! One half-turn choice works simultaneously for all lower levels, with arbitrary initial phase -/
namespace Frame

variable {u : Frame} {β : ℝ}

def Fewer (u : Frame) (β : ℝ) : Prop :=
  ∀ (j : ℤ) (s : Finset ℤ), (∀ i ∈ s, u.hit (u.D-1) β (j-β) i) →
    (#s:ℤ) ≤ max 0 ⌈((j:ℝ)-β)/u.σ⌉

theorem no_hits {A : ℝ} {s : Finset ℤ} (t : ∀ i, ¬u.hit (u.D-1) β A i)
    (r : ∀ i ∈ s, u.hit (u.D-1) β A i) : s = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr fun i w => t i (r i w)

theorem lower (c : u.Common) (l : 0 ≤ β) (b : β ≤ 1/2) :
    u.Fewer β ∨ u.Fewer (β+1/2) := by
  by_cases z : ∃ i, u.hit (u.D-1) β (-β) i
  · right
    obtain ⟨i,g⟩ := z
    obtain ⟨k,y⟩ := close g
    intro j s f
    rcases lt_trichotomy j 1 with h|rfl|h
    · have t : (j:ℝ) ≤ 0 := by exact_mod_cast (show j ≤ 0 by omega)
      have w : ∀ i, ¬u.hit (u.D-1) (β+1/2) ((j:ℝ)-(β+1/2)) i := by
        intro a v
        linarith only [extra v,t,c.small,l]
      rw [no_hits w f,card_empty,Nat.cast_zero]
      exact le_max_left _ _
    · rw [Int.cast_one,show 1-(β+1/2) = 1/2-β by ring] at f ⊢
      exact (switched_size c l y f).trans (le_max_right _ _)
    have t : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    exact (regular c f (by linarith only [b,t])).trans (le_max_right _ _)
  left
  intro j s f
  rcases le_or_gt j 0 with h|h
  · have t : (j:ℝ) ≤ 0 := by exact_mod_cast h
    have w : ∀ i, ¬u.hit (u.D-1) β ((j:ℝ)-β) i := by
      rintro i ⟨x,y⟩
      exact z ⟨i,by unfold hit; constructor <;> linarith only [t,x,y]⟩
    rw [no_hits w f,card_empty,Nat.cast_zero]
    exact le_max_left _ _
  have t : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  exact (regular c f (by linarith only [b,t])).trans (le_max_right _ _)

end Frame
end

end
end EPI.Moment.Rotation.Wide
