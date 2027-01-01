import EPI.RotationSwitch

/-! One fourth phase works at every integer threshold in the narrow speed window. No adjustment by a full turn of the short slope is required. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

namespace Profile

variable {u : Profile} {β : ℝ}

def Fewer (u : Profile) (β : ℝ) : Prop :=
  ∀ (j : ℤ) (s : Finset ℤ), (∀ i ∈ s, u.hit (u.D-1) β (j-β) i) →
    (#s:ℤ) ≤ max 0 ⌈((j:ℝ)-β)/u.σ⌉

theorem no_hits {A : ℝ} {s : Finset ℤ} (t : ∀ i, ¬u.hit (u.D-1) β A i)
    (r : ∀ i ∈ s, u.hit (u.D-1) β A i) : s = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr fun i w => t i (r i w)

theorem lower (u : Profile) (l : 0.345 ≤ β) (b : β ≤ 0.445) :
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
        linarith only [extra v,t,u.high,l]
      rw [no_hits w f,card_empty,Nat.cast_zero]
      exact le_max_left _ _
    · rw [Int.cast_one,show 1-(β+1/2) = 1/2-β by ring] at f ⊢
      exact (sparse l b y f).trans (le_max_right _ _)
    have t : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    exact (regular f (by linarith only [b,t])).trans (le_max_right _ _)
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
  exact (regular f (by linarith only [b,t])).trans (le_max_right _ _)

end Profile

end
end EPI.Moment.Rotation
