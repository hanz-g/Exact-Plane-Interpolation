import EPI.MomentPoles

/-! All layers of the lower direct test and every integer level of the upper direct test. Both use signed integer pole counts. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace Row

variable {r : Row}

theorem low_decreasing (s : r.Slopes) : Decreasing r.a r.lowR := by
  intro i j t _
  have y : 0 < r.den := s.1.trans s.2.1
  apply Int.ediv_le_ediv (by positivity)
  have g : r.j i ≤ r.j j := by unfold Row.j; omega
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left g (by have := s.1; omega)) _

theorem high_decreasing (s : r.Slopes) : Decreasing r.a r.highR := by
  intro i j t _
  have y : 0 < r.den := s.1.trans s.2.1
  apply Int.ediv_le_ediv (by positivity)
  have g : r.j i ≤ r.j j := by unfold Row.j; omega
  have u := mul_le_mul_of_nonneg_left g (show 0 ≤ 2*r.sig by have := s.1; omega)
  split_ifs <;> omega

theorem lower_all (s : r.Slopes) (v : r.Lower) : AllLayers r.a r.lowR r.lowT :=
  Dominates.layers v (low_decreasing s)

theorem lower_iff (s : r.Slopes) : r.Lower ↔ Reduced r.a r.lowR r.lowT :=
  dominance_iff_reduced (low_decreasing s)

def upperCount (r : Row) (k : ℤ) :=
  #{i ∈ range r.a | r.highR i-r.highR r.n ≤ k} ≤
    #{i ∈ range r.a | 0 ≤ r.highT i+r.highR r.n+k}

theorem upper_all (v : r.Upper) (k : ℤ) : r.upperCount k := by
  have y := v.2 (-r.highR r.n-k)
  unfold above at y
  rw [← range_eq_Ico] at y
  have i (x : ℕ) : -r.highR r.n-k ≤ -r.highR x ↔ r.highR x-r.highR r.n ≤ k := by omega
  have j (x : ℕ) :
      -r.highR r.n-k ≤ r.highT x ↔ 0 ≤ r.highT x + r.highR r.n + k := by omega
  simpa only [upperCount,i,j] using y

theorem upper_iff :
    r.Upper ↔ (∀ i, i < r.a → -1 ≤ r.highDegree i) ∧ ∀ k : ℤ, r.upperCount k := by
  refine ⟨fun h => ⟨h.1,upper_all h⟩,fun ⟨u,g⟩ => ⟨u,fun p => ?_⟩⟩
  have t := g (-r.highR r.n-p)
  unfold upperCount at t
  unfold above
  rw [← range_eq_Ico]
  have i (x : ℕ) : r.highR x-r.highR r.n ≤ -r.highR r.n-p ↔ p ≤ -r.highR x := by omega
  have j (x : ℕ) :
      0 ≤ r.highT x + r.highR r.n + (-r.highR r.n-p) ↔ p ≤ r.highT x := by omega
  simpa only [i,j] using t

end Row

end
end EPI.Tail.Middle
