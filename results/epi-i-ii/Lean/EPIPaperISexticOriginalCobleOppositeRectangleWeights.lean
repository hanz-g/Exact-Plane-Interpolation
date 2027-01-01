import EPIPaperISexticOriginalCobleManuscriptConstraintMatrix
import EPIPaperICobleWCanonicalGraphRowsLinear

/-! Exact ordinary monomial-rectangle weighted rows for the same
original opposite branch data. In the unshifted polynomial rectangle
the rows with graph exponent above p are identically zero, so retaining
only 0≤ν≤p gives the same constraints. No numerical elimination. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalCobleRectangleWeightIndex (p u : ℕ) :=
  ActualE0BranchIndex × Σ j : Fin (p+1), Fin (u-2*j.val)

def originalCobleRectangleWeightRowsLinear (p u : ℕ) :
    WChartRing K →ₗ[K] (OriginalCobleRectangleWeightIndex p u → K) :=
  LinearMap.pi (fun r =>
    (Polynomial.lcoeff K r.2.2.val).comp
      ((Polynomial.taylor (-originalCobleEulerAllBranchParameter K r.1)).comp
        (originalCanonicalGraphRowsLinear K p r.2.1)))

theorem original_Coble_rectangle_weight_row_readback (p u : ℕ)
    (G : WChartRing K) (r : OriginalCobleRectangleWeightIndex p u) :
    originalCobleRectangleWeightRowsLinear K p u G r =
      (Polynomial.taylor (-originalCobleEulerAllBranchParameter K r.1)
        (originalCanonicalGraphRows K p G r.2.1)).coeff r.2.2.val := rfl

theorem original_Coble_rectangle_weight_rows_zero_iff (p u : ℕ)
    (G : WChartRing K) (hP : G.natDegree≤p) :
    originalCobleRectangleWeightRowsLinear K p u G=0 ↔
      ∀ i : ActualE0BranchIndex, (branchParameter K)^u ∣
        branchSeriesMap K (-originalCobleEulerAllBranchParameter K i) G := by
  let rows := originalCanonicalGraphRows K p G
  have hRec : originalGraphExpandedPolynomial K p rows=G :=
    original_graph_canonical_rows_reconstruct K p G hP
  constructor
  · intro hRows i
    rw [←hRec]
    apply original_branch_series_weight_of_graph_row_orders K _ p u rows
    intro j
    apply shifted_linear_factor_pow_dvd_of_series_coeff K
      (-originalCobleEulerAllBranchParameter K i) (rows j) (u-2*j.val)
    intro l hl
    have he := congrFun hRows (i,⟨j,⟨l,hl⟩⟩)
    change (Polynomial.taylor (-originalCobleEulerAllBranchParameter K i)
      (rows j)).coeff l=0 at he
    simpa only [translateYToSeries_eq_polynomial_taylor,Polynomial.coeff_coe] using he
  · intro hW
    funext r
    have h := hW r.1
    rw [←hRec] at h
    have hz := branchSeriesGraphRows_vanish_below_of_weight K
      (-originalCobleEulerAllBranchParameter K r.1) p u rows h r.2.1 r.2.2.val (by
        have := r.2.2.isLt
        omega)
    rw [translateYToSeries_eq_polynomial_taylor,Polynomial.coeff_coe] at hz
    exact hz

def originalCobleRectangleMonomial (i j : ℕ) : WChartRing K :=
  Polynomial.C ((Polynomial.X : K[X])^i)*Polynomial.X^j

theorem original_Coble_rectangle_monomial_weight_entry (h p u : ℕ)
    (a : Grid h p) (r : OriginalCobleRectangleWeightIndex p u) :
    originalCobleRectangleWeightRowsLinear K p u
      (originalCobleRectangleMonomial K a.1.val a.2.val) r =
        (a.2.val.choose r.2.1.val : K)*
        ((a.1.val+2*(a.2.val-r.2.1.val)).choose r.2.2.val : K)*
        (-originalCobleEulerAllBranchParameter K r.1)^
          (a.1.val+2*(a.2.val-r.2.1.val)-r.2.2.val) := by
  let i := a.1.val
  let j := a.2.val
  let v := r.2.1.val
  let l := r.2.2.val
  have hRow : originalCanonicalGraphRows K p
      (originalCobleRectangleMonomial K i j) r.2.1 =
        Polynomial.C (j.choose v : K)*Polynomial.X^(i+2*(j-v)) := by
    unfold originalCanonicalGraphRows originalCobleRectangleMonomial
    change (Polynomial.taylor ((Polynomial.X : K[X])^2)
      (Polynomial.C ((Polynomial.X : K[X])^i)*Polynomial.X^j)).coeff v=_
    rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.taylor_X_pow,
      Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow,←pow_mul,←mul_assoc,←pow_add,
      ←Polynomial.C_eq_natCast,mul_comm]
  rw [original_Coble_rectangle_weight_row_readback K p u]
  change (Polynomial.taylor (-originalCobleEulerAllBranchParameter K r.1)
    (originalCanonicalGraphRows K p (originalCobleRectangleMonomial K i j) r.2.1)).coeff l=_
  rw [hRow,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.taylor_X_pow,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow]
  ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
