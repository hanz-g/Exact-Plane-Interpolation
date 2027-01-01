import EPI.MomentCount

/-! Exact passage from global dominance to all the layer tests. The layer offset j can be chosen arbitrarily in the forward direction. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

def Test (a : ℕ) (R T : ℕ → ℤ) (l j : ℕ) : Prop :=
  ∀ p : ℤ, T l < p → p ≤ R (l+j) →
    above R (l+j) a p ≤ above T (l+1) (a-j) p

def AllLayers (a : ℕ) (R T : ℕ → ℤ) : Prop :=
  ∀ l j, l+j < a → Test a R T l j

def Reduced (a : ℕ) (R T : ℕ → ℤ) : Prop :=
  ∀ l, l < a → ∃ j, l+j ≤ a ∧ (∀ i, i < j → R (l+i) ≤ T (a-1-i)) ∧
    (l+j < a → Test a R T l j)

variable {lo hi mid a i l j k : ℕ} {R T : ℕ → ℤ} {p : ℤ}

theorem Dominates.layers (h : Dominates a R T) (r : Decreasing a R) : AllLayers a R T := by
  intro l j u p v w
  have y := cut (Nat.zero_le _) u.le R p
  rw [initial r u w] at y
  have z := cut (Nat.zero_le l) (show l ≤ a by omega) T p
  rw [step (show l < a by omega) T,ite_eq_right (not_le.mpr v)] at z
  have e := cut (show l+1 ≤ a-j by omega) (Nat.sub_le a j) T p
  have := h p
  have := bound T 0 l p
  have := bound T (a-j) a p
  omega

theorem AllLayers.reduced (h : AllLayers a R T) : Reduced a R T := by
  intro l i
  exact ⟨0,by omega,fun _ g => by omega,fun w => h l 0 w⟩

theorem mirror (u : l+j ≤ a) (h : ∀ i, i < j → R (l+i) ≤ T (a-1-i)) (p : ℤ) :
    above R l (l+j) p ≤ above T (a-j) a p := by
  apply card_le_card_of_injOn (fun x => a-1-(x-l))
  · intro x e
    have ⟨g,w⟩ := mem_filter.mp e
    have := mem_Ico.mp g
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr (by simp only; omega),w.trans ?_⟩
    have y := h (x-l) (by omega)
    rwa [show l+(x-l)=x by omega] at y
  · intro x e y f g
    have := mem_Ico.mp (mem_filter.mp e).1
    have := mem_Ico.mp (mem_filter.mp f).1
    simp only at g
    omega

end
end EPI.Moment
