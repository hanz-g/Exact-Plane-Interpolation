import EPI.MiddleJoint
import EPI.MiddleExample

/-! Paper I, complete simultaneous verification on 9237 finite rows. No uniform fast-window principle is needed in these cases on the normalization. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

open EPI.Moment.Line

theorem partition : Partition 1 60000 9736 499 9237 := all_table.partition

theorem middle_partition : Partition 8184 60000 8408 0 8408 := large_table.partition

theorem assigned (d m : ℕ) (a : 8184 ≤ m) (b : m < 60000) (s : Strip d m) :
    AcceptedAt d m := large_table.accept a b s

theorem ranked (K : Type*) [Field K] [CharZero K] (d m : ℕ)
    (a : 8184 ≤ m) (b : m < 60000) (s : Strip d m) :
    ∃ r : Row, ∃ P : Fin 3 → ℕ → ℤ, r.d = d ∧ r.m = m ∧
      Parameters d m r.a r.b (speed r.p r.q) ∧ ShortSpan d m r.b ∧ RationalPoles r P ∧
      ∀ x : Fin 3 → K, (∀ i, x i ≠ 0) →
        Function.Injective (testMap r P x r.deg) ∧
        Function.Surjective (testMap r P x (r.deg+1)) ∧
        (Module.finrank K (LinearMap.ker (testMap r P x (r.deg+1))):ℤ) =
          r.a-fast d m r.a (floorSum r.b (speed r.p r.q)) := by
  obtain ⟨r,P,rfl,rfl,w⟩ := assigned d m a b s
  exact ⟨r,P,rfl,rfl,w.parameters,w.span,w.slopes,fun _ c => w.rank c⟩

theorem alternative (d m : ℕ) (a : 8184 ≤ m) (s : Strip d m) :
    AcceptedAt d m ∨ Single d m ∨ Pair d m := by
  rcases lt_or_ge m 60000 with v|v
  · exact Or.inl (assigned d m a v s)
  exact Or.inr (uniform s (by exact_mod_cast v))

end One

end
end EPI.Tail.Middle
