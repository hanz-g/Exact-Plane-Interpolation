import EPIPaperISexticOriginalCobleOppositeActualInverseCompletedWeight
import EPIPaperICobleWLocalCompletedGraphRowsReverse
import EPIPaperICobleWBranchGraphRowsReverse
import EPIPaperICobleWCanonicalGraphRowExpansion

/-! Recover the exact opposite branch series order at −a
from the actual completed inverse weighted polynomial. The graph
rows and polynomial are the existing literal canonical pair. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedCartierLift
open EPI.CobleFractionalOrderTransfer
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i

theorem original_Coble_actual_inverse_eigen_orders_imply_opposite_branch_weight
    (G : WChartRing K) (h p u₀ : ℕ) (hG : G.natDegree ≤ p)
    (hCoe : ∀ k, (G.coeff k).natDegree ≤ h) (i : ActualE0BranchIndex)
    (hEigen : ∀ j : Fin (h+1), FractionalAtLeast (cobleCompletionInto K) PowerSeries.X
      ((u₀ : ℤ)-2*((h : ℤ)-(j.val : ℤ))).toNat
      (originalCompletedEigenArray K i h (originalCobleWPolynomialBinaryForm K G h p) j)) :
    (branchParameter K)^u₀ ∣ branchSeriesMap K (-a K i) G := by
  let rows := originalCanonicalGraphRows K p G
  have hr : originalGraphExpandedPolynomial K p rows = G :=
    original_graph_canonical_rows_reconstruct K p G hG
  have ha : a K i ≠ 0 :=
    EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  have hW : completedShiftMap K (-a K i) (originalGraphExpandedPolynomial K p rows) ∈
      weightIdeal (Polynomial.C (PowerSeries.X : PowerSeries K)) Polynomial.X u₀ := by
    rw [hr]
    exact original_Coble_actual_inverse_eigen_orders_imply_opposite_completed_weight
      K G h p u₀ hG hCoe i hEigen
  have hRows := completed_shift_weight_implies_original_graph_row_orders K (-a K i)
    (neg_ne_zero.mpr ha) p u₀ rows hW
  have hb := original_branch_series_weight_of_graph_row_orders K (-a K i) p u₀ rows hRows
  rw [hr] at hb
  exact hb

end EPIPaperISexticProj.E0AlgebraicSpecialization
