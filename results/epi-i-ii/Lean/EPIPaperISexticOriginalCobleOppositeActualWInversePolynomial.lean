import EPIPaperISexticOriginalCobleOppositeActualWInverseOrdinaryRegular
import EPIPaperISexticOriginalCobleOppositeInversePolynomialReconstruction

/-! The true inverse (13.5) polynomial exists from the literal old
W polynomial and its original branch weight constraints. Keep
the completed inverse eigen order at every original marked fibre,
ready for the reciprocal-coordinate weighted transfer. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleOppositeRuling EPI.CobleFractionalOrderTransfer EPIPaperI.CobleWBranchSeries
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev T (h : ℕ) (u₀ : ℤ) := originalCobleOppositeFractionTransform K h u₀

theorem original_Coble_actual_W_old_weight_constructs_inverse_polynomial
    (P : WChartRing K) (h q p t : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ) = 2*(h : ℤ)-u₀) (hN : p+20*t = q+20*h)
    (hP : P.natDegree ≤ q) (hCoe : ∀ k, (P.coeff k).natDegree ≤ h)
    (hOld : ∀ i : ActualE0BranchIndex, (branchParameter K)^t ∣ branchSeriesMap K (a K i) P) :
    ∃ G : WChartRing K,
      G.natDegree ≤ p ∧ (∀ k, (G.coeff k).natDegree ≤ h) ∧
      originalCobleWPolynomialBinaryForm K G h p =
        (T K h u₀).symm (originalCobleWPolynomialBinaryForm K P h q) ∧
      ∀ (i : ActualE0BranchIndex) (j : Fin (h+1)),
        FractionalAtLeast (cobleCompletionInto K) PowerSeries.X
          (u₀-2*((h : ℤ)-(j.val : ℤ))).toNat
          (originalCompletedEigenArray K i h (originalCobleWPolynomialBinaryForm K G h p) j) := by
  let F := originalCobleWPolynomialBinaryForm K P h q
  obtain ⟨b,hb,hDegree⟩ := original_Coble_W_binary_form_base_coefficient_degree K P h q
  have hReg (j : Fin (h+1)) (i : ActualE0BranchIndex) :
      FractionalAtLeast (cobleCompletionInto K) PowerSeries.X 0
        (originalCobleOppositeCompletedRatMap K i
          (((T K h u₀).symm F).val.coeff (binaryCoeffExponent h j))) :=
    original_Coble_actual_W_old_weight_inverse_ordinary_regular K P h q t u₀ ht hP hCoe i (hOld i) _
  obtain ⟨G,hG,hGdeg,hForm⟩ := original_Coble_inverse_actual_binary_form_reconstructs_polynomial
    K h q p t u₀ ht hN F b hb hDegree hReg
  refine ⟨G,hG,hGdeg,hForm,?_⟩
  intro i j
  rw [hForm]
  exact original_Coble_actual_W_old_weight_inverse_eigen_orders K P h q t u₀ ht hP hCoe i (hOld i) j

end EPIPaperISexticProj.E0AlgebraicSpecialization
