import EPI.MomentBinomial

/-! Arbitrary vanishing rows force a leading vector supported on the first k entries to be zero when at least k such rows vanish. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

variable {K : Type*} [Field K] [CharZero K] {a n k j : ℕ}

def moment (a : ℕ) (x : ℕ → K) (k : ℕ) :=
  ∑ j ∈ range a, ((a-1-j).choose k:K)*x j

theorem prefix_zero {rows : Finset ℕ} (x : ℕ → K) (g : rows ⊆ range a)
    (h : ∀ k ∈ rows, moment a x k = 0)
    (v : ∀ j, rows.card ≤ j → j < a → x j = 0) :
    ∀ j, j < a → x j = 0 := by
  have u : rows.card ≤ a := (card_le_card g).trans_eq (card_range _)
  let f := rows.orderEmbOfFin rfl
  have t : ∀ i, f i ∈ rows := rows.orderEmbOfFin_mem rfl
  have d : ∀ i, f i ≤ a-1 := fun i => Nat.le_sub_one_of_lt (mem_range.mp (g (t i)))
  have w : (fun i : Fin rows.card => x i) = 0 := by
    apply consecutive _ (n:=a-1) (by omega) f f.injective d
    intro i
    rw [Fin.sum_univ_eq_sum_range (fun j => ((a-1-j).choose (f i):K)*x j)]
    refine Eq.trans (sum_subset (range_mono u) ?_) (h _ (t i))
    intro j y b
    rw [mem_range] at y b
    rw [v j (not_lt.mp b) y,mul_zero]
  intro j e
  rcases lt_or_ge j rows.card with b|b
  · exact congrFun w ⟨j,b⟩
  exact v j b e

end
end EPI.Moment
