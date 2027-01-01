import BiranIIStandardSmoothChartPair
import BiranIIProjReadPower

/-! Remove the chart-pair hypothesis; this stage does *not* postulate a proof that
the restrictions of the Rees-Proj have the required algebra type. -/
namespace BiranII
noncomputable section
universe u
variable {K A R : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K A] [CommRing R] [Algebra A R]
    (p : A →ₐ[K] K) (r : ∀ t : projIndex (atPoint p), R →ₐ[A] projChart (atPoint p) t)

def standard_smooth_projReadPowerEquiv (hr : ∃ t, Function.Injective (r t)) (n : ℕ) :
    ↥(atPoint p ^ n) ≃ₗ[A] ↥((projReadIdeal r n).restrictScalars A) :=
  projReadPowerEquiv p r n (standard_smooth_center_has_pair p) hr

end
end BiranII
