import EPI.MomentJetBounds

/-! The upper count alone forces every column degree to be at least −1. No field or geometry is needed for this implication. -/

namespace EPI.Moment.Line
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap Polynomial

variable {a i : ℕ} {e : ℤ} {L R : ℕ → ℤ} {q : ℕ → ℕ}

theorem automatic_degree (r : Decreasing a R)
    (l : ∀ i j, i ≤ j → j < a → L i ≤ L j)
    (d : Dominates a (level a e L q) R) (v : i < a) : -1 ≤ e+L i+R i := by
  by_contra! y
  let p := R i+1
  have b : above R 0 a p ≤ i := by
    rw [← cut (Nat.zero_le i) v.le,empty r (show R i < p by dsimp [p]; omega),add_zero]
    simpa using bound R 0 i p
  have c : i+1 ≤ above (level a e L q) 0 a p := by
    rw [← card_range (i+1)]
    apply card_le_card_of_injOn (fun j => a-1-j)
    · intro j h
      have g := mem_range.mp h
      refine mem_filter.mpr ⟨mem_Ico.mpr (by dsimp;omega),?_⟩
      dsimp only [level,capacity,p]
      rw [show a-1-(a-1-j)=j by omega]
      have := l j i (by omega) v
      omega
    · intro x h z j t
      have := mem_range.mp h
      have := mem_range.mp j
      dsimp only at t
      omega
  exact Nat.not_succ_le_self _ (c.trans ((d p).trans b))

end
end EPI.Moment.Line
