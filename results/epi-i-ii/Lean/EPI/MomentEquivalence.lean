import EPI.MomentLayers

/-! Pair the preliminary discards with the reflected moments. Descending induction then recovers every global level count. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

variable {lo hi mid a i l j k : ℕ} {R T : ℕ → ℤ} {p : ℤ}

theorem Reduced.suffix (g : Reduced a R T) (r : Decreasing a R) (p : ℤ)
    (b : l ≤ a) : above R l a p ≤ above T l a p := by
  induction b using Nat.decreasingInduction with
  | self => simp [above]
  | of_succ l u ih =>
    rcases le_or_gt p (T l) with t|t
    · rw [step u,step u T,ite_eq_left t]
      split <;> omega
    obtain ⟨j,x,y,z⟩ := g l u
    have m := mirror x y p
    rw [← cut (Nat.le_add_right l j) x R,← cut (show l ≤ a-j by omega) (Nat.sub_le a j) T]
    rcases x.eq_or_lt with e|e
    · rw [e,show above R a a p = 0 by simp [above]]
      rw [e] at m
      omega
    have w : above R (l+j) a p ≤ above T (l+1) (a-j) p := by
      rcases le_or_gt p (R (l+j)) with t'|t'
      · exact z e p t t'
      rw [empty r t']
      exact Nat.zero_le _
    rw [step (show l < a-j by omega) T,ite_eq_right (not_le.mpr t)]
    omega

theorem dominance_iff_layers (r : Decreasing a R) :
    Dominates a R T ↔ AllLayers a R T :=
  ⟨fun h => h.layers r,fun g p => g.reduced.suffix r p (Nat.zero_le _)⟩

theorem dominance_iff_reduced (r : Decreasing a R) :
    Dominates a R T ↔ Reduced a R T :=
  ⟨fun h => (h.layers r).reduced,fun g p => g.suffix r p (Nat.zero_le _)⟩

def capacity (n : ℕ) (e : ℤ) (L q : ℕ → ℤ) (i : ℕ) := q i-e-L (n-i)-1

theorem first_eligible {e : ℤ} {L q : ℕ → ℤ} (u : l+j ≤ a) (y : ∀ i, 0 ≤ q i)
    (x : ∀ i, i < j → e+L i+R (l+i) < 0) :
    ∀ i, i < j → R (l+i) ≤ capacity (a-1) e L q (a-1-i) := by
  intro i t
  unfold capacity
  rw [show a-1-(a-1-i)=i by omega]
  have := x i t
  have := y (a-1-i)
  omega

end
end EPI.Moment
