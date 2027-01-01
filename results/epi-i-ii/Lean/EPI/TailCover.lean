import EPI.TailDiscrepancy

/-! The eight rational centers certify the entire speed interval, with explicit overlap cuts. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {n : ℕ} {z : ℝ}

theorem segment (b : 5400 ≤ n) (p q : ℕ)
    (c : Nat.Coprime p q) (h : 1 ≤ q) {l u : ℝ} (a : l ≤ z) (d : z ≤ u)
    (left : 1/(2*(q:ℝ)) + (q-1)/2 * ((p:ℝ)/q-l + 1/5400) ≤ 0.035)
    (right : 1/(2*(q:ℝ)) + (q-1)/2 * (u-(p:ℝ)/q + 1/5400) ≤ 0.035) :
    |discrepancy n z| ≤ 0.035 := by
  have k : (0:ℝ) ≤ ((q:ℝ)-1)/2 :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by norm_num)
  have y : 1/(n:ℝ) ≤ 1/5400 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast b)
  apply (discrepancy_bound c h (by omega : 0 < n) z).trans
  rcases le_total z ((p:ℝ)/q) with v|v
  · apply le_trans _ left
    rw [abs_of_nonpos (sub_nonpos.mpr v)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) k)
  apply le_trans _ right
  rw [abs_of_nonneg (sub_nonneg.mpr v)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) k)

set_option maxHeartbeats 800000 in
theorem eight_intervals (b : 5400 ≤ n) (l : 0.4063 ≤ z) (u : z ≤ 0.41624) :
    |discrepancy n z| ≤ 0.035 := by
  rcases le_total z 0.4074 with u0|l1
  · exact segment b 24 59 (by decide) (by decide) l u0 (by norm_num) (by norm_num)
  rcases le_total z 0.4086 with u1|l2
  · exact segment b 20 49 (by decide) (by decide) l1 u1 (by norm_num) (by norm_num)
  rcases le_total z 0.4100 with u2|l3
  · exact segment b 9 22 (by decide) (by decide) l2 u2 (by norm_num) (by norm_num)
  rcases le_total z 0.4114 with u3|l4
  · exact segment b 23 56 (by decide) (by decide) l3 u3 (by norm_num) (by norm_num)
  rcases le_total z 0.4122 with u4|l5
  · exact segment b 7 17 (by decide) (by decide) l4 u4 (by norm_num) (by norm_num)
  rcases le_total z 0.4138 with u5|l6
  · exact segment b 19 46 (by decide) (by decide) l5 u5 (by norm_num) (by norm_num)
  rcases le_total z 0.41558 with u6|l7
  · exact segment b 17 41 (by decide) (by decide) l6 u6 (by norm_num) (by norm_num)
  exact segment b 47 113 (by decide) (by decide) l7 u (by norm_num) (by norm_num)

end
end EPI.Tail
