import EPIPaperISexticOriginalCobleOppositeManuscriptJ
import EPIPaperISexticOriginalCobleWeightedPairFrameScalarArithmetic

/-! The actual signed (13.5) readback identifies every coefficient
of the manuscript J polynomial with the normalized leading
coefficient of the original F. No calibration witness is needed
for this purely exact change-of-ruling readback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0PairIndex) (b : Bool) := originalCobleEulerAllBranchParameter K (b,i)
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev p (i : ActualE0PairIndex) (b : Bool) := (P K).derivative.eval (a K i b)
private abbrev H (i : ActualE0PairIndex) (b : Bool) := paramPolynomial (RingHom.id K) (a K i b) (formA K)

theorem original_Coble_manuscript_J_coeff_readback_normalized_top
    (i : ActualE0PairIndex) (b : Bool) (F G : WChartRing K) (h q n t varpi k : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)+u₀=2*(h : ℤ))
    (hFq : F.natDegree ≤ q) (hFh : ∀ j, (F.coeff j).natDegree ≤ h)
    (hWeight : (branchParameter K)^t ∣ branchSeriesMap K (a K i b) F)
    (hTransform : originalCobleOppositeFractionTransform K h u₀
      (originalCobleWPolynomialBinaryForm K G h n) = originalCobleWPolynomialBinaryForm K F h q) :
    (originalCobleOppositeManuscriptJPolynomial K (b,i) G h n varpi u₀).coeff k =
      (PowerSeries.coeff t (branchSeriesMap K (a K i b) F)).coeff k /
        originalCobleWeightedPairDenominator K i b t varpi := by
  let c := PowerSeries.coeff t (branchSeriesMap K (a K i b) F)
  let m := H K i b
  let p' := p K i b
  have hJ := congrArg (fun f : K[X] => f.coeff k)
    (original_Coble_actual_13_5_manuscript_J_readback K (b,i) F G h q n t varpi u₀ ht hFq hFh hWeight hTransform)
  rw [Polynomial.coeff_C_mul] at hJ
  calc
    _ = ((p')^t*m^varpi)⁻¹*c.coeff k := hJ.symm
    _ = _ := by
      change ((p')^t*m^varpi)⁻¹*c.coeff k = c.coeff k/((p')^t*m^varpi)
      rw [div_eq_mul_inv,mul_comm]

end EPIPaperISexticProj.E0AlgebraicSpecialization
