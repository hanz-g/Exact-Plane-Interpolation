import BiranIIStableOuter
import BiranIIExhaust

/-! The choice of a common cutoff changes neither of the total
    dimensions nor the predicted bound. No numerical cutoff is assumed. -/
namespace BiranII
open Module
noncomputable section
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Z] [Module K Z]
  (F : ∀ j, V →ₗ[K] Layer K j) (J : ∀ j, Layer K j →ₗ[K] Z)

def exhausted (s : ℕ) : Prop := orderFlag F s = ⊥ ∧ previous J s = ⊤

def collisionCost (s : ℕ) := ∑ j ∈ Finset.range s, (outerSize F j - innerSize J j)

theorem exhaust_later {s t : ℕ} (he : exhausted F J s) (h : s ≤ t) :
    exhausted F J t :=
  ⟨eq_bot_iff.mpr ((order_anti F h).trans he.1.le),
    eq_top_iff.mpr (he.2.ge.trans (previous_mono J h))⟩

theorem exhaust_common (h : ∃ d, orderFlag F d = ⊥) (g : ∃ d, previous J d = ⊤) :
    ∃ s, exhausted F J s := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := g
  exact ⟨max d e,eq_bot_iff.mpr ((order_anti F (le_max_left d e)).trans hd.le),
    eq_top_iff.mpr (he.ge.trans (previous_mono J (le_max_right d e)))⟩

variable [FiniteDimensional K V] [FiniteDimensional K Z]

theorem exhaust_totals {s : ℕ} (he : exhausted F J s) :
    (∑ j ∈ Finset.range s, outerSize F j) = finrank K V ∧
    (∑ j ∈ Finset.range s, innerSize J j) = finrank K Z := by
  rw [outer_sum,inner_sum,he.1,he.2,finrank_bot,finrank_top,Nat.sub_zero]
  exact ⟨rfl,rfl⟩

theorem exhaust_tail {s t : ℕ} (he : exhausted F J s) (h : s ≤ t) :
    outerSize F t = 0 ∧ innerSize J t = 0 := by
  have a := exhaust_later F J he h
  have b := exhaust_later F J he (Nat.le_succ_of_le h)
  have u := initial_step F t
  have v := symbol_step J t
  rw [a.1,b.1,finrank_bot] at u
  rw [a.2,b.2,finrank_top] at v
  omega

theorem cost_later {s t : ℕ} (he : exhausted F J s) (h : s ≤ t) :
    collisionCost F J t = collisionCost F J s := by
  unfold collisionCost
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro j _ hj
  have a := (exhaust_tail F J he (Nat.le_of_not_lt (mt Finset.mem_range.mpr hj))).1
  rw [a,Nat.zero_sub]

end
end BiranII
