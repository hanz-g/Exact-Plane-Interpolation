import EPIPaperISexticOriginalCobleOppositeManuscriptJNormalizedTop
import EPIPaperISexticOriginalCoblePhysicalPairCommonScalarCalibration

/-! Last exact scalar-only bridge from the genuine two physical
top coefficients to the literal original manuscript J row. Both
physical premises (same global c from E_i, same structural ell_d
and literal F top coefficient from W) are deliberately explicit,
not asserted by this algebra lemma. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0PairIndex) (b : Bool) := originalCobleEulerAllBranchParameter K (b,i)
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev H (i : ActualE0PairIndex) (b : Bool) := paramPolynomial (RingHom.id K) (a K i b) (formA K)
private abbrev R (i : ActualE0PairIndex) := originalCobleCubicOtherBranchProduct K i

theorem original_Coble_physical_pair_top_to_manuscript_J_row
    (i : ActualE0PairIndex) (F G : WChartRing K) (d q h n t varpi k : ℕ)
    (u₀ : ℤ) (κ c ell : K) (raw : Bool → K)
    (hκ : κ≠0) (hd : d=6*q+varpi) (hk : 2*k≤t)
    (ht : (t : ℤ)+u₀=2*(h : ℤ))
    (hFq : F.natDegree≤q) (hFh : ∀ j, (F.coeff j).natDegree≤h)
    (hWeight : ∀ b, (branchParameter K)^t ∣ branchSeriesMap K (a K i b) F)
    (hTransform : originalCobleOppositeFractionTransform K h u₀
      (originalCobleWPolynomialBinaryForm K G h n)=originalCobleWPolynomialBinaryForm K F h q)
    (hTop : ∀ b,
      (PowerSeries.coeff t (branchSeriesMap K (a K i b) F)).coeff k =
        (ell*(H K i b)^d)*raw b*((P K).derivative.eval (a K i b))^(t-2*k))
    (hCal : ∀ b, c=ell*((H K i b)^6)^q*
      ((((H K i b)^6)*(κ*(R K i).eval (a K i b)/(H K i b)^3)^2)⁻¹)^k*raw b) :
    (originalCobleOppositeManuscriptJPolynomial K (false,i) G h n varpi u₀).coeff k =
      (originalCobleOppositeManuscriptJPolynomial K (true,i) G h n varpi u₀).coeff k := by
  have hPair := original_Coble_physical_common_scalar_pair_calibration K i d q t k varpi κ c ell raw hκ hd hk hCal
  have hRead (b : Bool) :
      (originalCobleOppositeManuscriptJPolynomial K (b,i) G h n varpi u₀).coeff k =
        originalCoblePhysicalNormalizedPairCoefficient K i b d t k varpi (ell*raw b) := by
    calc
      _ = (PowerSeries.coeff t (branchSeriesMap K (a K i b) F)).coeff k /
          originalCobleWeightedPairDenominator K i b t varpi :=
        original_Coble_manuscript_J_coeff_readback_normalized_top K i b F G h q n t varpi k u₀
          ht hFq hFh (hWeight b) hTransform
      _ = ((ell*(H K i b)^d)*raw b*((P K).derivative.eval (a K i b))^(t-2*k)) /
          originalCobleWeightedPairDenominator K i b t varpi :=
        congrArg (fun x : K => x/originalCobleWeightedPairDenominator K i b t varpi) (hTop b)
      _ = _ := by
        unfold originalCoblePhysicalNormalizedPairCoefficient
        simp only [div_eq_mul_inv]
        ring
  exact (hRead false).trans (hPair.trans (hRead true).symm)
end EPIPaperISexticProj.E0AlgebraicSpecialization
