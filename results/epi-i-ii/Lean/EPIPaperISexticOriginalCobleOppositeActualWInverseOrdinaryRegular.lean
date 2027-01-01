import EPIPaperISexticOriginalCobleWBinaryCompletedRepresentation
import EPIPaperISexticOriginalCobleOppositeCompletedEigenRegularOrdinary
import EPIPaperICobleWCanonicalGraphRowExpansion

/-! For the literal polynomial from the original W chart, the old
twenty local weights imply the actual inverse homogeneous coefficients
are regular at every true determinant fibre. The representation in
the completed field is proved for this same polynomial, not assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleOppositeRuling EPI.CobleFractionalOrderTransfer
open EPI.CobleWeightedPolynomialCoefficientIdeal EPIPaperI.CobleWBranchSeries
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev T (h : ℕ) (u₀ : ℤ) := originalCobleOppositeFractionTransform K h u₀

theorem original_Coble_actual_W_old_weight_inverse_eigen_orders
    (P : WChartRing K) (h q t : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ) = 2*(h : ℤ)-u₀)
    (hP : P.natDegree ≤ q) (hCoe : ∀ k, (P.coeff k).natDegree ≤ h)
    (i : ActualE0BranchIndex)
    (hOld : (branchParameter K)^t ∣ branchSeriesMap K (a K i) P) :
    ∀ j : Fin (h+1), FractionalAtLeast (cobleCompletionInto K) PowerSeries.X
      (u₀-2*((h : ℤ)-(j.val : ℤ))).toNat
      (originalCompletedEigenArray K i h
        ((T K h u₀).symm (originalCobleWPolynomialBinaryForm K P h q)) j) := by
  let rows := originalCanonicalGraphRows K q P
  let F := originalCobleWPolynomialBinaryForm K P h q
  have hRows : originalGraphExpandedPolynomial K q rows = P :=
    original_graph_canonical_rows_reconstruct K q P hP
  have hW : (branchParameter K)^t ∣
      branchSeriesMap K (a K i) (originalGraphExpandedPolynomial K q rows) := by
    rw [hRows]
    exact hOld
  have hActual : (completedShiftMap K (a K i) (originalGraphExpandedPolynomial K q rows)).map
      (cobleCompletionInto K) = originalCompletedShiftedHomogeneousEval K i
        (MvPolynomial.map (originalCobleOppositeCompletedRatMap K i) F.val) :=
    (congrArg (fun R => (completedShiftMap K (a K i) R).map (cobleCompletionInto K)) hRows).trans
      (original_W_binary_completed_representation K i P h q hP hCoe)
  exact original_actual_old_weight_implies_inverse_opposite_eigen_orders K i h q t u₀ ht F rows hW hActual

theorem original_Coble_actual_W_old_weight_inverse_ordinary_regular
    (P : WChartRing K) (h q t : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ) = 2*(h : ℤ)-u₀)
    (hP : P.natDegree ≤ q) (hCoe : ∀ k, (P.coeff k).natDegree ≤ h)
    (i : ActualE0BranchIndex)
    (hOld : (branchParameter K)^t ∣ branchSeriesMap K (a K i) P) :
    ∀ m : Fin 2 →₀ ℕ, FractionalAtLeast (cobleCompletionInto K) PowerSeries.X 0
      (originalCobleOppositeCompletedRatMap K i
        (((T K h u₀).symm (originalCobleWPolynomialBinaryForm K P h q)).val.coeff m)) := by
  have hW := original_Coble_actual_W_old_weight_inverse_eigen_orders K P h q t u₀ ht hP hCoe i hOld
  apply original_completed_eigen_regular_implies_ordinary_coefficients K i h
    ((T K h u₀).symm (originalCobleWPolynomialBinaryForm K P h q))
  intro j
  obtain ⟨r,hr⟩ := hW j
  refine ⟨PowerSeries.X^(u₀-2*((h : ℤ)-(j.val : ℤ))).toNat*r,?_⟩
  rw [pow_zero,one_mul,map_mul,map_pow]
  exact hr

end EPIPaperISexticProj.E0AlgebraicSpecialization
