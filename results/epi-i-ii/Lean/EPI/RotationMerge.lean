import EPI.RotationGrid

/-! Signed length of the full interval plus the surviving indices of a rotation block. The count remains valid when the first interval is empty. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

variable {s t : Finset ℤ} {a b d : ℤ} {k : ℕ} {H v X z w c : ℝ}

theorem merge (p : ∀ i ∈ t, b ≤ i) (u : ∀ i, a ≤ i → i < b → i ∈ s)
    (r : ∀ i ∈ t, a ≤ i → i ∈ s) :
    b-a+(#t:ℤ) ≤ (#s:ℤ) := by
  have h : Disjoint (Ico a b) t :=
    disjoint_left.mpr fun i v g => not_le_of_gt (mem_Ico.mp v).2 (p i g)
  have g : Ico a b ∪ t ⊆ s ∪ Ico b a := by
    intro i e
    rcases mem_union.mp e with l|l
    · have y := mem_Ico.mp l
      exact mem_union_left _ (u i y.1 y.2)
    rcases le_or_gt a i with y|y
    · exact mem_union_left _ (r i l y)
    exact mem_union_right _ (mem_Ico.mpr ⟨p i l,y⟩)
  have e := (card_le_card g).trans (card_union_le _ _)
  rw [card_union_of_disjoint h,Int.card_Ico,Int.card_Ico] at e
  omega

theorem count_block (l : 0 < v) (e : ⌈H⌉+k ≤ ⌈H+v⌉)
    (g : ∀ i : ℤ, X ≤ i → (i:ℝ) < H+v → (H ≤ i → arc c w i ≤ z) → i ∈ s) :
    ⌈H⌉-⌈X⌉+(hits k (c+w*⌈H⌉) w z:ℤ) ≤ (#s:ℤ) := by
  let f (i : ℕ) := ⌈H⌉+(i:ℤ)
  let A := {i ∈ range k | Int.fract ((c+w*⌈H⌉)+w*(i:ℕ)) ≤ z}
  have q : Function.Injective f := by intro i j; unfold f; omega
  have y : hits k (c+w*⌈H⌉) w z = #(A.image f) := (card_image_of_injective A q).symm
  rw [y]
  apply merge
  · intro i a
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    unfold f
    omega
  · intro i b m
    have u := Int.lt_ceil.mp m
    exact g i (Int.ceil_le.mp b) (by linarith) (fun e => (not_le.mpr u e).elim)
  intro i b v
  obtain ⟨j,h,rfl⟩ := mem_image.mp b
  obtain ⟨n,x⟩ := mem_filter.mp h
  have y := mem_range.mp n
  apply g _ (Int.ceil_le.mp v)
  · rw [← Int.lt_ceil]
    unfold f
    omega
  intro _
  unfold arc f
  rw [Int.cast_add,Int.cast_natCast,mul_add,← add_assoc]
  exact x

end
end EPI.Moment.Rotation
