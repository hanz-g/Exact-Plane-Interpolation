import EPI.MomentMatching
import Mathlib.Data.Fin.Tuple.Sort

/-! All integer levels reduce to comparing the descending rearrangements. This works with ties and arbitrary signed pole orders. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

def ordered (a : ℕ) (T : ℕ → ℤ) : Fin a → ℤ :=
  let f := fun i : Fin a => T i
  f ∘ Tuple.sortDesc f

variable {lo hi mid a i l j k : ℕ} {R T : ℕ → ℤ} {p : ℤ}

theorem ordered_card (a : ℕ) (T : ℕ → ℤ) (p : ℤ) :
    #{i | p ≤ ordered a T i} = above T 0 a p := by
  let f := fun i : Fin a => T i
  let e := Tuple.sortDesc f
  unfold above
  rw [← range_eq_Ico]
  apply card_bij (fun i _ => (e i).val)
  · intro i t
    exact mem_filter.mpr ⟨mem_range.mpr (e i).isLt,(mem_filter.mp t).2⟩
  · intro x _ y _ h
    exact e.injective (Fin.ext h)
  · intro i t
    obtain ⟨u,w⟩ := mem_filter.mp t
    let j : Fin a := ⟨i,mem_range.mp u⟩
    refine ⟨e.symm j,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change p ≤ T (e (e.symm j)).val
      rw [e.apply_symm_apply]
      exact w
    · rw [e.apply_symm_apply]

theorem ordered_iff (i : Fin a) : p ≤ ordered a T i ↔ i.val < above T 0 a p := by
  rw [← ordered_card]
  exact (Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.antitone_sortDesc (fun j : Fin a => T j))).symm

theorem dominance_iff_sorted :
    Dominates a R T ↔ ∀ i : Fin a, ordered a R i ≤ ordered a T i := by
  constructor
  · intro d i
    exact (ordered_iff i).mpr (lt_of_lt_of_le ((ordered_iff i).mp le_rfl) (d _))
  · intro h p
    by_contra! c
    have v : above T 0 a p < a := by have := bound R 0 a p; omega
    let i : Fin a := ⟨above T 0 a p,v⟩
    exact lt_irrefl i.val ((ordered_iff i).mp (((ordered_iff i).mpr c).trans (h i)))

theorem sorted_criterion (r : Decreasing a R) :
    Reduced a R T ↔ ∀ i : Fin a, ordered a R i ≤ ordered a T i :=
  (dominance_iff_reduced r).symm.trans dominance_iff_sorted

end
end EPI.Moment
