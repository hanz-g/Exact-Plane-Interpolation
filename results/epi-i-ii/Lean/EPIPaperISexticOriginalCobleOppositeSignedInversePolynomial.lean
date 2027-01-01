import EPIPaperISexticOriginalCobleOppositeActualWInversePolynomial
import EPIPaperISexticOriginalCobleOppositeActualInverseBranchWeight

/-! Original §13.1 has signed u=h−x. Retain the same inverse polynomial
for all signed u; the required opposite branch order is [u]₊, not u
silently replaced inside the rational ruling transformation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i

theorem original_Coble_actual_signed_inverse_polynomial_with_opposite_weight
    (F : WChartRing K) (h q p t : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ) = 2*(h : ℤ)-u₀) (hN : p+20*t=q+20*h)
    (hF : F.natDegree ≤ q) (hCoe : ∀ k, (F.coeff k).natDegree ≤ h)
    (hOld : ∀ i : ActualE0BranchIndex, (branchParameter K)^t ∣ branchSeriesMap K (a K i) F) :
    ∃ G : WChartRing K, G.natDegree ≤ p ∧ (∀ k, (G.coeff k).natDegree ≤ h) ∧
      originalCobleWPolynomialBinaryForm K G h p =
        (originalCobleOppositeFractionTransform K h u₀).symm (originalCobleWPolynomialBinaryForm K F h q) ∧
      ∀ i : ActualE0BranchIndex, (branchParameter K)^u₀.toNat ∣ branchSeriesMap K (-a K i) G := by
  obtain ⟨G,hG,hGdeg,hForm,hEigen⟩ :=
    original_Coble_actual_W_old_weight_constructs_inverse_polynomial K F h q p t u₀ ht hN hF hCoe hOld
  refine ⟨G,hG,hGdeg,hForm,?_⟩
  intro i
  by_cases hu : 0 ≤ u₀
  · apply original_Coble_actual_inverse_eigen_orders_imply_opposite_branch_weight K G h p u₀.toNat hG hGdeg i
    intro j
    rw [Int.toNat_of_nonneg hu]
    exact hEigen i j
  · rw [Int.toNat_of_nonpos (le_of_lt (lt_of_not_ge hu)),pow_zero]
    exact one_dvd _

end EPIPaperISexticProj.E0AlgebraicSpecialization
