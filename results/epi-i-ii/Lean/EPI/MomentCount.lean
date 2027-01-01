import EPI.Strip

/-! The count Above at an integer pole uses a half-open index interval. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

def above (f : ℕ → ℤ) (lo hi : ℕ) (p : ℤ) :=
  #{i ∈ Ico lo hi | p ≤ f i}

def Dominates (a : ℕ) (R T : ℕ → ℤ) : Prop := ∀ p, above R 0 a p ≤ above T 0 a p

def Decreasing (a : ℕ) (R : ℕ → ℤ) : Prop :=
  ∀ ⦃i j⦄, i ≤ j → j < a → R j ≤ R i

variable {lo hi mid a i l j k : ℕ} {R T : ℕ → ℤ} {p : ℤ}

theorem cut (r : lo ≤ mid) (s : mid ≤ hi) (f : ℕ → ℤ) (p : ℤ) :
    above f lo mid p + above f mid hi p = above f lo hi p := by
  unfold above
  rw [← Ico_union_Ico_eq_Ico r s,filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive ..))]

theorem bound (f : ℕ → ℤ) (lo hi : ℕ) (p : ℤ) : above f lo hi p ≤ hi-lo :=
  (card_filter_le _ _).trans_eq (Nat.card_Ico ..)

theorem full (g : ∀ j, lo ≤ j → j < hi → p ≤ R j) : above R lo hi p = hi-lo := by
  have t : ∀ i ∈ Ico lo hi, p ≤ R i := fun i h => g i (mem_Ico.mp h).1 (mem_Ico.mp h).2
  rw [above,filter_true_of_mem t,Nat.card_Ico]

theorem step (u : l < a) (T : ℕ → ℤ) (p : ℤ) :
    above T l a p = above T (l+1) a p + if p ≤ T l then 1 else 0 := by
  rw [← cut (Nat.le_succ l) u,add_comm]
  by_cases v : p ≤ T l <;> simp [above,filter_singleton,v]

theorem initial (r : Decreasing a R) (h : i < a) (w : p ≤ R i) :
    above R 0 i p = i := by
  rw [full (fun j _ e => w.trans (r e.le h)),Nat.sub_zero]

theorem empty (r : Decreasing a R) (t : R i < p) : above R i a p = 0 := by
  rw [above,card_eq_zero,filter_eq_empty_iff]
  intro j h
  have g := mem_Ico.mp h
  exact not_le.mpr ((r g.1 g.2).trans_lt t)

end
end EPI.Moment
