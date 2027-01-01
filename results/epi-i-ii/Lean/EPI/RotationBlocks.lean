import EPI.MomentPerturb

/-! Finite integer intervals with one omission in each block of a prescribed tail. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

variable {s : Finset ℤ} {a b h m : ℤ} {n : ℕ}

def Holes (s : Finset ℤ) (h m : ℤ) : Prop :=
  ∀ i : ℤ, h ≤ i → ∃ j, i ≤ j ∧ j < i+m ∧ j ∉ s

theorem blocks (u : s ⊆ Ico a b) (v : Holes s h m) (p : 0 < m)
    (g : a ≤ b - m*n) (k : h ≤ b - m*n) :
    (#s:ℤ)+n ≤ b-a := by
  let start (i : Fin n) := b-m*n + m*i.val
  have w (i : Fin n) : b-m*n ≤ start i := by
    unfold start
    exact le_add_of_nonneg_right (by positivity)
  choose f r using fun i : Fin n => v (start i) (k.trans (w i))
  have z (i : Fin n) : start i+m ≤ b := by
    have y := mul_le_mul_of_nonneg_left
      (show (i.val:ℤ)+1 ≤ n by omega) p.le
    unfold start
    linarith only [y]
  have t : StrictMono f := by
    intro i j l
    have e : (i.val:ℤ)+1 ≤ j.val := by omega
    have y := mul_le_mul_of_nonneg_left e p.le
    have q : start i+m ≤ start j := by unfold start; linarith only [y]
    exact lt_of_lt_of_le (r i).2.1 (q.trans (r j).1)
  have d : Disjoint s (univ.image f) := by
    rw [disjoint_left]
    intro i q y
    obtain ⟨j,_,rfl⟩ := mem_image.mp y
    exact (r j).2.2 q
  have v' : s ∪ univ.image f ⊆ Ico a b := by
    intro i e
    rcases mem_union.mp e with q|q
    · exact u q
    obtain ⟨j,_,rfl⟩ := mem_image.mp q
    exact mem_Ico.mpr ⟨g.trans ((w j).trans (r j).1),((r j).2.1).trans_le (z j)⟩
  have l := card_le_card v'
  rw [card_union_of_disjoint d,card_image_of_injective _ t.injective,card_univ,
    Fintype.card_fin,Int.card_Ico] at l
  have : 0 ≤ m*n := by positivity
  omega

def Inside (s : Finset ℤ) (a b : ℝ) : Prop :=
  ∀ i ∈ s, a ≤ (i:ℝ) ∧ (i:ℝ) < b

variable {x y W : ℝ}

theorem Inside.sub (p : Inside s x y) : s ⊆ Ico ⌈x⌉ ⌈y⌉ := by
  intro i h
  have v := p i h
  exact mem_Ico.mpr ⟨Int.ceil_le.mpr v.1,Int.lt_ceil.mpr v.2⟩

theorem Inside.short (p : Inside s x y) (u : 0 ≤ W) (v : y-x ≤ W) :
    (#s:ℤ) ≤ ⌈W⌉ := by
  have e : ⌈y⌉ ≤ ⌈x⌉ + ⌈W⌉ := by
    rw [Int.ceil_le,Int.cast_add]
    linarith only [v,Int.le_ceil x,Int.le_ceil W]
  have l := card_le_card p.sub
  rw [Int.card_Ico] at l
  have := Int.ceil_nonneg u
  omega

end
end EPI.Moment.Rotation
