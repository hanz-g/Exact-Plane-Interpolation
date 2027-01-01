import EPIPaperICobleWCanonicalGraphRowExpansion
import EPIProductTwistCoefficientBox

/-! Literal Taylor graph-row extraction is K-linear. It is the same
coefficient array already shown to reconstruct the original W
polynomial when the outer degree is bounded. -/
noncomputable section
namespace EPIPaperI.CobleWBranchSeries
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

def originalCanonicalGraphRowsLinear (q : ℕ) (j : Fin (q+1)) :
    WChartRing K →ₗ[K] K[X] where
  toFun p := originalCanonicalGraphRows K q p j
  map_add' p r := by
    unfold originalCanonicalGraphRows
    rw [map_add,Polynomial.coeff_add]
  map_smul' c p := by
    change originalCanonicalGraphRows K q (c • p) j = c • originalCanonicalGraphRows K q p j
    unfold originalCanonicalGraphRows
    have hl : c • p = Polynomial.C (Polynomial.C c)*p := Algebra.smul_def c p
    let r := (Polynomial.taylor ((Polynomial.X : K[X])^2) p).coeff j.val
    have hr : c • r = Polynomial.C c*r := Algebra.smul_def c r
    change (Polynomial.taylor ((Polynomial.X : K[X])^2) (c • p)).coeff j.val = c • r
    rw [hl,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,hr]

end EPIPaperI.CobleWBranchSeries
