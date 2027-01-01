import EPIPaperISexticOriginalCobleOppositeActualWInversePolynomial
import EPIPaperISexticOriginalCobleOppositeActualInverseBranchWeight
import EPIPaperISexticOriginalCobleOppositeGraphRowQuotients

/-! Literal inverse of (13.5), with the exact opposite graph expansion
of Section 13.2. The original polynomial and all original marked
branch weights are retained. No coefficient regularity, inverse
polynomial, opposite weight, or divisor count is assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev PNeg := (originalCobleEulerAllBranchPolynomial K).comp (-Polynomial.X)
private abbrev T (h : ℕ) (u₀ : ℤ) := originalCobleOppositeFractionTransform K h u₀

theorem original_Coble_inverse_opposite_graph_expansion_of_actual_old_weights
    (F : WChartRing K) (h q p t u₀ varpi : ℕ)
    (ht : (t : ℤ)=2*(h : ℤ)-(u₀ : ℤ))
    (hN : p+20*t=q+20*h) (hNum : h+2*p=6*varpi+20*u₀)
    (hF : F.natDegree ≤ q) (hCoe : ∀ k, (F.coeff k).natDegree ≤ h)
    (hOld : ∀ i : ActualE0BranchIndex, (branchParameter K)^t ∣ branchSeriesMap K (a K i) F) :
    ∃ (G : WChartRing K) (U : Fin (p+1) → K[X]),
      G.natDegree ≤ p ∧ (∀ k, (G.coeff k).natDegree ≤ h) ∧
      originalCobleWPolynomialBinaryForm K G h p =
        (T K h (u₀ : ℤ)).symm (originalCobleWPolynomialBinaryForm K F h q) ∧
      (∀ i : ActualE0BranchIndex, (branchParameter K)^u₀ ∣ branchSeriesMap K (-a K i) G) ∧
      (∀ j, originalCanonicalGraphRows K p G j = (PNeg K)^(u₀-2*j.val)*U j) ∧
      (∀ j, (U j).natDegree ≤ min (6*varpi+38*j.val) (h+2*(p-j.val))) ∧
      G = ∑ j : Fin (p+1), Polynomial.C ((PNeg K)^(u₀-2*j.val)*U j)*(Z K-(Y K)^2)^j.val := by
  obtain ⟨G,hG,hGdeg,hForm,hEigen⟩ :=
    original_Coble_actual_W_old_weight_constructs_inverse_polynomial
      K F h q p t (u₀ : ℤ) ht hN hF hCoe hOld
  have hOpp (i : ActualE0BranchIndex) : (branchParameter K)^u₀ ∣ branchSeriesMap K (-a K i) G :=
    original_Coble_actual_inverse_eigen_orders_imply_opposite_branch_weight K G h p u₀
      hG hGdeg i (hEigen i)
  obtain ⟨U,hRows,hDegree,hSum⟩ := original_Coble_opposite_graph_rows_factor_and_degree
    K h p u₀ varpi hNum G hG hGdeg hOpp
  exact ⟨G,U,hG,hGdeg,hForm,hOpp,hRows,hDegree,hSum⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
