import BiranIIChartPower
import BiranIISmoothDescent
import BiranIIAffineGluing

/-! For a genuine standard smooth surface chart, the vanishing condition
at a rational point is the ideal-power test on every localized Rees chart.
The zero index gives a unit ideal; no positive order is assumed. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [IsDomain A] [Algebra.FiniteType K A]
  [Algebra.IsStandardSmoothOfRelativeDimension 2 K A]
  (L : Type*) [Field L] [Algebra A L] [IsFractionRing A L]

theorem localized_power_criterion (p : A →ₐ[K] K) (n : ℕ) (a : A) :
    (∀ f ∈ atPoint p, ∀ hf : f ≠ 0,
      let C := localizedChart (Localization.Away f) L hf (atPoint p)
      algebraMap A C a ∈ ((atPoint p) ^ n).map (algebraMap A C)) ↔
    a ∈ atPoint p ^ n := by
  let _ : Algebra.IsStandardSmooth K A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 2
  have h := smooth_exceptional (L := L) p (mark_separates (K := K))
    ((mv_smooth_iff K A).mpr inferInstance) (ex_tangent (K := K)) n a
  refine Iff.trans ?_ h
  constructor
  · intro t f hi hf
    exact (chart_power_test hf (localizedChartEquiv (Localization.Away f) L hf
      (atPoint p) hi) hi a n).mp (t f hi hf)
  · intro t f hi hf
    exact (chart_power_test hf (localizedChartEquiv (Localization.Away f) L hf
      (atPoint p) hi) hi a n).mpr (t f hi hf)

end
end BiranII
