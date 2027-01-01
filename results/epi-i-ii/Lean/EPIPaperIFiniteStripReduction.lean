import EPIPaperIEqualTailFromCone

/-! Exact finite remainder of I, §9. The threshold comes from the
critical asymptotic input. At most one degree per smaller order
survives, computed with an integer square root. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {K L : Type*} [Field K] [Field L] {P : Fin 10 → K × K}
  {m : Fin 10 → ℕ} {d : ℕ} {x w : Fin 10 → ℝ} {r : ℝ} {U : Set (Fin 10 → ℝ)}
open EPI.TenSmall EPI.Ten.Nagata EPI.Sextic EPI.Ten


def firstAbove (m : ℕ) := Nat.sqrt (10*m^2) + 1

theorem firstAbove_le {m : ℕ} : firstAbove m ≤ d ↔ 10*m^2 < d^2 := by
  rw [firstAbove,Nat.succ_le_iff,Nat.sqrt_lt,pow_two d]

theorem strip_degree {m : ℕ} (h : Strip d m) : d = firstAbove m := by
  have a : 10*m^2 < d^2 := by exact_mod_cast h.2.2.1
  have l := firstAbove_le.mpr a
  have f : 10*m^2 < (firstAbove m)^2 := firstAbove_le.mp le_rfl
  have b : Strip (firstAbove m) m := by
    refine ⟨Int.natCast_nonneg _,h.2.1,by exact_mod_cast f,?_⟩
    refine lt_of_le_of_lt ?_ h.2.2.2
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right l 3) _
  exact_mod_cast h.unique b

def smallStrip (M : ℕ) :=
  ∀ m : Fin M, Strip (firstAbove m.val) m.val →
    upperAt (orders m.val) (firstAbove m.val)

theorem finite_reduction (s : sequenceRank equalUnit) :
    ∃ M : ℕ, exactAfter M ∧ Cofinal ∧ (AllEqual ↔ smallStrip M) := by
  obtain ⟨M,g,q,r⟩ := sequence_reduction s
  refine ⟨M,g,q,r.trans ⟨?_,?_⟩⟩
  · intro t m l
    unfold upperAt
    rw [length_eq,← χ_pospart]
    exact t _ _ m.isLt l
  intro t d m b l
  obtain rfl := strip_degree l
  rw [χ_pospart,← length_eq]
  exact t ⟨m,b⟩ l

end
end EPI.Directional
