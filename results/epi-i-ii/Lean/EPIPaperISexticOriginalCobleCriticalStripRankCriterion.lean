import EPIPaperISexticOriginalCobleCriticalStripMatrixBound
import EPIPaperISexticOriginalCobleOppositeRectangleMatrix
import EPICobleOriginalPlaneExactBinomialSquareEvaluation
import EPICobleOneVeryGeneralMarkedConfigurationAllPlaneSystems

/-! Paper I. Turn the actual graph bound into a certificate on the
    rectangle used for the finite calculation. The implication is one-way.
    The same uncountable-field configuration works for all certified pairs. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open BiranII EPIShared.ActualAtSitesMatrix EPI.CobleManuscriptArithmetic
open EPI.ProductTwistCoefficientBox EPI.CobleWeightedPolynomialSubspace
open EPI.CobleOriginalPlaneExactSquareEvaluation EPI.CobleOneVeryGeneralMarkedConfiguration
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_critical_strip_planeDim_le_graph
    (d m : ℕ) (hs : originalCriticalStripSquare d m) :
    planeDim (fun _ : Fin 10 => m) (universalGenericMarks K (ι := Fin 10)) (d+1) ≤
      Fintype.card (OriginalGraphColumnIndex (h d m) (p d m) (varpi d)) -
        (originalCobleManuscriptConstraintMatrix K (h d m) (p d m) (t d m) (varpi d) (u d m)).rank := by
  rw [← original_Coble_manuscript_matrix_nullity_of_rank,
    ← original_Coble_manuscript_constraint_matrix_mulVecLin]
  exact original_critical_strip_planeDim_le_manuscript_matrix_nullity K d m hs

def originalRectangleNullity (d m : ℕ) : ℕ :=
  Fintype.card (Grid (h d m) (p d m)) -
    (originalCobleRectangleConstraintMatrix K (h d m) (p d m) (t d m) (varpi d) (u d m)).rank

theorem original_critical_strip_planeDim_le_rectangle
    (d m : ℕ) (hs : originalCriticalStripSquare d m) :
    planeDim (fun _ : Fin 10 => m) (universalGenericMarks K (ι := Fin 10)) (d+1) ≤
      originalRectangleNullity K d m := by
  obtain ⟨hx,hr,hr2⟩ := original_critical_strip_square_hypotheses d m hs
  obtain ⟨_,_,_,_,hNum,_,_,_,_⟩ := original_critical_strip_arithmetic d m hx hr hr2
  unfold originalRectangleNullity
  rw [original_Coble_rectangle_matrix_nullity_eq_graph_nullity K _ _ _ _ _ hNum]
  exact original_critical_strip_planeDim_le_graph K d m hs

theorem original_critical_strip_exact_of_rectangle
    (d m : ℕ) (hs : originalCriticalStripSquare d m)
    (hc : originalRectangleNullity K d m ≤ (d+2).choose 2 - 10*(m+1).choose 2) :
    planeExact (fun _ : Fin 10 => m) (universalGenericMarks K (ι := Fin 10)) (d+1) := by
  apply Nat.le_antisymm _ (space_lower _ _ _)
  rw [original_plane_tri_eq_binomial, original_ten_equal_jetLength_binomial]
  exact (original_critical_strip_planeDim_le_rectangle K d m hs).trans hc

theorem original_one_configuration_for_all_certified_critical_pairs [Uncountable K] :
    ∃ z : Fin 10 → K × K, Function.Injective (fun i => (z i).1) ∧ Function.Injective z ∧
      (∀ (n : Fin 10 → ℕ) (D : ℕ),
        planeDim n z D = planeDim n (universalGenericMarks K (ι := Fin 10)) D) ∧
      ∀ d m : ℕ, originalCriticalStripSquare d m →
        originalRectangleNullity K d m ≤ (d+2).choose 2 - 10*(m+1).choose 2 →
        planeDim (fun _ : Fin 10 => m) z (d+1) = (d+2).choose 2 - 10*(m+1).choose 2 ∧
        ((d+2).choose 2 = 10*(m+1).choose 2 →
          ∃ e : Lower K (d+1) ≃ₗ[K] Targets K (fun _ : Fin 10 => m),
            e.toLinearMap = atSites (fun _ : Fin 10 => m) z (d+1)) := by
  obtain ⟨z, hfirst, hz, hall⟩ :=
    exists_one_distinct_marked_configuration_realizing_all_universal_planeDim K (ι := Fin 10)
  refine ⟨z, hfirst, hz, hall, ?_⟩
  intro d m hs hc
  have he : planeExact (fun _ : Fin 10 => m) z (d+1) :=
    (hall _ _).trans (original_critical_strip_exact_of_rectangle K d m hs hc)
  exact ⟨original_ten_equal_planeExact_binomial z d m he,
    original_ten_equal_evaluation_iso_of_exact_chi_zero z d m he⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
