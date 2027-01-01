import EPIPaperICommonNefJetStatement
import EPI.Range8183
import EPI.SexticBounds
import EPIPaperIStripCriterion
import EPIPaperIFiniteStripReduction

/-! I, A. Use only Proposition 13.2 in the precise critical strip and split at 8184 and 60000. No rational cones. -/

namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open EPI.Ten.Nagata EPI.TenSmall EPI.Sextic
open EPI.Directional EPI.Incidence.Marked
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! I, Theorem A. Proposition 13.2 is used on the critical degrees only. The two inequalities of §9 translate exactly, with no auxiliary rational cones. -/
theorem small_093 (g : EPI.Ten.VeryGeneral v) {d m : ℕ} (h : m ≤ 8183) (t : Strip d m) :
    TheoremOneOneAt v d m := by
  have p : 1 ≤ m := by have := t.2.1; omega
  exact (statement_eq g.inj d m).mpr ((at_minimum g d m).mpr
    ((EPI.Roster.Five.through8183 m p (by omega)).eq t))

theorem statement_093 (g : EPI.Ten.VeryGeneral v) :
    TheoremOneOne v ↔ ∀ d m : ℕ, 8184 ≤ m → Strip d m → TheoremOneOneAt v d m := by
  refine ⟨fun h d m _ _ => h d m,fun h => ?_⟩
  have z : StripUpper := by
    intro d m s
    rcases lt_or_ge m 8184 with l|l
    · have p := s.2.1
      exact EPI.Roster.Five.through8183 m (by omega) l d s
    exact ((at_minimum g d m).mp ((statement_eq g.inj d m).mp (h d m l s))).le
  intro d m
  exact (statement_eq g.inj d m).mpr ((at_minimum g d m).mpr (strip_iff_all.mp z d m))

theorem statement_real_093 (g : EPI.Ten.VeryGeneral v) :
    TheoremOneOne v ↔ ∀ d m : ℕ, 8184 ≤ m → 0 < (d:ℝ) - Real.sqrt 10 * m →
      (d:ℝ) - Real.sqrt 10 * m < Real.sqrt 10 - 3 → TheoremOneOneAt v d m := by
  refine ⟨fun h d m _ _ _ => h d m,fun h => (statement_093 g).mpr ?_⟩
  intro d m b s
  have l := (strip_real s.1 s.2.1).mp s
  push_cast at l
  exact h d m b l.1 l.2
end

section
/-! I, §§12–13. Each of the two remaining statements needs only the degree selected by the integer square root in the paper. -/
theorem from_middle_and_tail_093 (g : EPI.Ten.VeryGeneral v)
    (middle : ∀ m : ℕ, 8184 ≤ m → m < 60000 →
      (firstAbove m+3)^2 < 10*(m+1)^2 → TheoremOneOneAt v (firstAbove m) m)
    (tail : ∀ m : ℕ, 60000 ≤ m →
      (firstAbove m+3)^2 < 10*(m+1)^2 → TheoremOneOneAt v (firstAbove m) m) :
    TheoremOneOne v := by
  apply (statement_093 g).mpr
  intro d m h s
  obtain rfl := strip_degree s
  have u : (firstAbove m+3)^2 < 10*(m+1)^2 := by exact_mod_cast s.2.2.2
  exact (lt_or_ge m 60000).elim (fun k => middle m h k u) (fun k => tail m k u)

theorem critical_093 (m : ℕ) (p : 0 < m) :
    Strip (firstAbove m) m ↔ (firstAbove m+3)^2 < 10*(m+1)^2 := by
  refine ⟨fun s => ?_,fun h => ?_⟩
  · exact_mod_cast s.2.2.2
  have l : 10*m^2 < (firstAbove m)^2 := firstAbove_le.mp le_rfl
  exact ⟨Int.natCast_nonneg _,by omega,by exact_mod_cast l,by exact_mod_cast h⟩
end

end
end EPI.Incidence.Coble.GeometricNef
