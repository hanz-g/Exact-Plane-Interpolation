import EPI.MomentEquivalence

/-! One permutation proves every pole inequality. A bit set certifies surjectivity, hence injectivity on the finite interval. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

def marks (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => marks f i ||| 2^(f i)

def scan (g : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => g i && scan g i

def matchAt (a : ℕ) (R T : ℕ → ℤ) (f : ℕ → ℕ) :=
  (marks f a == 2^a-1) && scan (fun i => decide (R i ≤ T (f i))) a

variable {lo hi mid a i l j k : ℕ} {R T : ℕ → ℤ} {p : ℤ}

variable {f : ℕ → ℕ} {g : ℕ → Bool}

theorem scanned (u : scan g a = true) (w : i < a) : g i = true := by
  induction a with
  | zero => omega
  | succ a ih =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp u
    rcases Nat.eq_or_lt_of_le (show i ≤ a by omega) with e|e
    · exact e.symm ▸ x
    · exact ih y e

theorem marked (u : (marks f a).testBit i = true) : i ∈ (range a).image f := by
  induction a with
  | zero => simp [marks] at u
  | succ a ih =>
    rw [marks,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true_iff,decide_eq_true_eq] at u
    rw [range_add_one,image_insert,mem_insert]
    exact u.elim (fun h => Or.inr (ih h)) (fun h => Or.inl h.symm)

theorem permutation (u : marks f a = 2^a-1) :
    (range a).image f = range a ∧ Set.InjOn f ↑(range a) := by
  have t : range a ⊆ (range a).image f := by
    intro i h
    apply marked
    rw [u,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact mem_range.mp h
  have e := (eq_of_subset_of_card_le t card_image_le).symm
  exact ⟨e,card_image_iff.mp (congrArg card e)⟩

theorem match_sound (u : matchAt a R T f = true) : Dominates a R T := by
  obtain ⟨y,s⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨v,w⟩ := permutation (beq_iff_eq.mp y)
  intro p
  unfold above
  rw [← range_eq_Ico]
  apply card_le_card_of_injOn f
  · intro i h
    have ⟨b,c⟩ := mem_filter.mp h
    have t := of_decide_eq_true (scanned s (mem_range.mp b))
    exact mem_filter.mpr ⟨v ▸ (mem_image_of_mem f b), c.trans t⟩
  · exact w.mono (filter_subset ..)

end
end EPI.Moment
