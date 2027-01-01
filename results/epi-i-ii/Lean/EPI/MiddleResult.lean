import EPI.MomentAccepted
import EPI.MiddleVerified
import EPI.Range8183

/-! Paper I, Proposition 12.2. Verified assignment of all 9237 rows and the exact 499-case complement. The passage to geometric ranks is conditional outside the matrix range. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Roster.Five

theorem assignment : PartitionFast 1 60000 9736 499 9237 := all_roster.partition

theorem intermediate_assignment : PartitionFast 8184 60000 8408 0 8408 :=
  intermediate.partition

theorem assigned (d m : ℕ) (a : 8184 ≤ m) (b : m < 60000) (s : Strip d m) :
    Accepted d m := intermediate.accept a b s

def Input (m : ℕ) : Prop :=
  ∀ d : ℕ, Strip d m → ∃ c : Criteria d m,
    m < 21322 → ∀ r : Row, r.d = d → r.m = m →
      Parameters d m r.a r.b (speed r.p r.q) → r.Fast →
        c.Fast r.a r.b (speed r.p r.q)

theorem above {m : ℕ} (a : 8184 ≤ m) (g : Input m) : CheckedAt m := by
  apply checked_of_bound
  intro d s
  obtain ⟨c,f⟩ := g d s
  rcases lt_or_ge m 21322 with b|b
  · obtain ⟨r,i,j,p,x,t⟩ := assigned d m a (by omega) s
    exact c.accept p (c.short p x) (f b r i j p t)
  exact (joint_to_infinity d m b s).elim c.single c.pair

theorem strip_checked {m : ℕ} (g : 8184 ≤ m → Input m) : CheckedAt m := by
  rcases lt_or_ge m 8184 with t|t
  · intro d s
    have v : 0 < m := by exact_mod_cast s.2.1
    exact through8183 m v t d s
  exact above t (g t)

theorem strip_exact (K : Type*) [Field K] [CharZero K] {d m : ℕ}
    (s : Strip d m) (g : 8184 ≤ m → Input m) :
    BiranII.genericExact K (fun _ : Fin 10 => m) (d+1) := (strip_checked g).exact s K

end
end EPI.Tail.Middle
