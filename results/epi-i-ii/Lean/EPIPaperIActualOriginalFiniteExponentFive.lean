import EPIPaperIActualOriginalUniformRankParameters

/-! The actual original homogeneous exponent needed by the native
marked cubic realization is at least five on every unclosed critical
strip pair. This is a direct integer inequality, not a finite-table
search or cone-eventual growth statement. -/
namespace EPI.Incidence.Coble.ActualTail
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked
open EPI.Mixed

theorem actual_equal_finite_x_ge_five {d m : ℕ}
    (h : 8208 ≤ m) (s : EPI.Tail.Strip d m) :
    5 ≤ (EPI.Mixed.numbers (((d:ℤ),fun _ => (m:ℤ)):Div)).x := by
  change 5 ≤ -pair (((d:ℤ),fun _ => (m:ℤ)):Div) Cusp.slow
  rw [actual_tail_equal_slow_pair,neg_neg]
  change 5 ≤ 19*(m:ℤ)-6*(d:ℤ)
  by_contra! x
  have hm : (8208:ℤ) ≤ m := by exact_mod_cast h
  have hp : 0 ≤ 6*((d:ℤ)+3)-(19*(m:ℤ)+14) := by omega
  have hq : 0 ≤ 6*((d:ℤ)+3)+(19*(m:ℤ)+14) := by omega
  have t := mul_nonneg hp hq
  have v := mul_nonneg (show 0 ≤ (m:ℤ)-200 by omega)
    (show 0 ≤ (m:ℤ) by omega)
  have hs := s.2.2.2
  nlinarith only [t,v,hs,hm]

end
end EPI.Incidence.Coble.ActualTail
