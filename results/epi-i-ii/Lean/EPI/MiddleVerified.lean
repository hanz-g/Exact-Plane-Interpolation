import EPI.MiddleTable
import EPI.MiddleCounts

/-! Paper I, Proposition 12.2. Cardinalities and unreduced geometric inputs are distinguished. All selected direct witnesses are checked. The last interval needs only the common fast window. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

theorem table_partition : Partition 1 60000 9736 499 9237 8528 := all_roster.census.partition

theorem large_partition : Partition 8184 60000 8408 0 8408 8243 := intermediate.census.partition

theorem parameters (d m : ℕ) (a : 8184 ≤ m) (b : m < 60000) (s : Strip d m) :
    ∃ (x y : ℕ) (w : ℚ), Parameters d m x y w ∧ ShortSpan d m y :=
  intermediate.census.parameters d m a b s

theorem joint_interval (d m : ℕ) (a : 21322 ≤ m) (b : m < 60000) (s : Strip d m) :
    Single d m := last_roster.census.uniform d m a b s

theorem joint_to_infinity (d m : ℕ) (a : 21322 ≤ m) (s : Strip d m) :
    Single d m ∨ Pair d m := by
  rcases lt_or_ge m 60000 with b|b
  · exact Or.inl (joint_interval d m a b s)
  exact EPI.Tail.uniform s (by exact_mod_cast b)

theorem checked {m : ℕ} (a : 21322 ≤ m) (t : GeometricInput m) :
    EPI.Roster.Five.CheckedAt m := by
  apply checked_of_bound
  intro d s
  obtain ⟨c⟩ := t d s
  exact (joint_to_infinity d m a s).elim c.single c.pair

end
end EPI.Tail.Middle
