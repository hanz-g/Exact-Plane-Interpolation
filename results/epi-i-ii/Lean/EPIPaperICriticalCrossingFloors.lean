import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

/-! The two literal integer bounds of Paper I, Lemma 3.1. This is only the
rounding of monomial exponents of one term with both weighted constraints;
it makes no claim that a scheme section admits these simultaneous symbols. -/
namespace EPIPaperI.CriticalCrossingFloors

private theorem crossing_bound
    (p q a b h j wf ws : ℕ) (hp : 0 < p) (ha : h ≤ a)
    (hx : q * h ≤ wf) (hlow : wf + p * b ≤ ws + q * a)
    (hOther : ws ≤ p * j + (wf - q * h)) :
    b - (q * (a - h)) / p ≤ j := by
  have hcross : p * b + q * h ≤ p * j + q * a := by omega
  by_cases hbj : b ≤ j
  · exact Nat.le_trans (Nat.sub_le b ((q * (a - h)) / p)) hbj
  · have hj : j ≤ b := by omega
    have hB : p * (b - j) + p * j = p * b := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hj]
    have hA : q * (a - h) + q * h = q * a := by
      rw [← Nat.mul_add, Nat.sub_add_cancel ha]
    have hprod : (b - j) * p ≤ q * (a - h) := by
      rw [Nat.mul_comm (b - j) p]
      omega
    have hdiv := (Nat.le_div_iff_mul_le hp).2 hprod
    omega

theorem fast_symbol_floor_bound
    (p q a b h j wf ws : ℕ) (hp : 0 < p) (hh : h ≤ a)
    (hFastWeight : q * h ≤ wf) (hFastFirst : wf + p * b ≤ ws + q * a)
    (hSlowWeight : ws ≤ p * j + (wf - q * h)) :
    b - (q * (a - h)) / p ≤ j :=
  crossing_bound p q a b h j wf ws hp hh hFastWeight hFastFirst hSlowWeight

theorem slow_symbol_floor_bound
    (p q a b h j wf ws : ℕ) (hq : 0 < q) (hj : j ≤ b)
    (hSlowWeight : p * j ≤ ws) (hSlowFirst : ws + q * a ≤ wf + p * b)
    (hFastWeight : wf ≤ q * h + (ws - p * j)) :
    a - (p * (b - j)) / q ≤ h :=
  crossing_bound q p b a j h ws wf hq hj hSlowWeight hSlowFirst hFastWeight

/-- At the reference weights qa and pb, the two top t-degree-zero
coefficients have the opposite divisor order b and a, respectively. -/
theorem crossing_reference_top_orders
    (p q a b h j : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (p * b ≤ p * j + (q * a - q * a) → b ≤ j) ∧
      (q * a ≤ q * h + (p * b - p * b) → a ≤ h) := by
  constructor
  · intro e
    have z := fast_symbol_floor_bound p q a b a j (q * a) (p * b)
      hp le_rfl le_rfl (by omega) e
    simpa only [Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] using z
  · intro e
    have z := slow_symbol_floor_bound p q a b h b (q * a) (p * b)
      hq le_rfl le_rfl (by omega) e
    simpa only [Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] using z

end EPIPaperI.CriticalCrossingFloors
