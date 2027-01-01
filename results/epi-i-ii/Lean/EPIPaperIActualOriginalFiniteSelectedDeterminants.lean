import EPIPaperIActualOriginalMiddleSelectedModel
import EPIPaperIActualOriginalUniformSelectedRankInput
import EPIEllipticActualFiniteBoth

/-! The exact finite selected parameters give the original two marked
determinants without any cone-eventual interval. An auxiliary real
scale supplies only the harmless RangeData cutoff and changes no powers,
speed, label or profile. -/
namespace EPI.Incidence.Coble.ActualTail
noncomputable section
set_option autoImplicit false
open Finset EPI.Incidence.Marked
open TwoWeights SmoothingWithArcs
open EPI.Mixed EPI.Elliptic

theorem actual_parameters_finite_determinants {d m a c : ℤ} {z : ℚ}
    (q : EPI.Tail.Parameters d m a c z)
    (hs : EPI.Tail.Span d m c ∨ EPI.Tail.ShortSpan d m c)
    (hc : EPI.Period.Clean EPI.Incidence.Marked.w d m c) :
    RangeData ((d,fun _ => m):Div) (20*(c:ℝ)) a c.toNat z ∧
      Both ((d,fun _ => m):Div) a (c.toNat-1) z := by
  have hpos := q.slowPow
  have hu : 0 ≤ c := by omega
  have hn : c.toNat-1+1 = c.toNat := by omega
  have hnc : ((c.toNat-1+1:ℕ):ℤ)=c := by rw [hn]; exact Int.toNat_of_nonneg hu
  have sl := actual_parameters_slow_data q
  have hreal : (0:ℝ) ≤ c := by exact_mod_cast hu
  have cap : (((⟨a,c⟩ : Powers).b):ℝ) ≤ 0.095*(20*(c:ℝ)) := by
    change (c:ℝ) ≤ 0.095*(20*(c:ℝ))
    linarith only [hreal]
  have rd : RangeData ((d,fun _ => m):Div) (20*(c:ℝ)) a c.toNat z :=
    (actual_finite_slow_range sl cap).1
  have r : RangeData ((d,fun _ => m):Div) (20*(c:ℝ)) a (c.toNat-1+1) z := by
    rw [hn]
    exact rd
  refine ⟨rd,?_⟩
  rcases hs with h|h
  · exact actual_equal_Both_of_span r.profile (by rw [hnc]; exact h)
      (by rw [hnc]; exact hc)
  · exact actual_equal_Both_of_short_span r.profile (by rw [hnc]; exact h)

end
end EPI.Incidence.Coble.ActualTail
