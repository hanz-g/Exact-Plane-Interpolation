import EPIPaperISexticOriginalCobleCriticalStripFiniteTable
import EPICobleOriginalGraphManuscriptColumnClosedBound
import EPI.SexticBounds

/-! Paper I, Proposition 13.1. The kernel, certification rule, sizes and
the small-order estimate all use the same displayed manuscript matrix.
No minor or a priori bound on its rank enters the upper bound. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj BiranII EPIShared.ActualAtSitesMatrix
open EPI.CobleManuscriptArithmetic EPI.CobleWeightedPolynomialSubspace
open EPI.CobleOriginalPlaneExactSquareEvaluation
set_option autoImplicit false
universe v

theorem proposition_thirteen_one (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (d m : ℕ) (hs : originalCriticalStripSquare d m) :
    let n := fun _ : Fin 10 => m
    let z := universalGenericMarks K (ι := Fin 10)
    let M := originalCobleManuscriptConstraintMatrix
      K (h d m) (p d m) (t d m) (varpi d) (u d m)
    let N := Module.finrank K (LinearMap.ker M.mulVecLin)
    planeDim n z (d+1) ≤ N ∧
    (N ≤ (d+2).choose 2 - 10*(m+1).choose 2 → planeExact n z (d+1)) ∧
    Fintype.card (OriginalCobleManuscriptRowIndex (h d m) (p d m) (t d m)) =
      p d m * (p d m+1) + 10 * (1 + min (h d m) (t d m / 2)) ∧
    Fintype.card (OriginalGraphColumnIndex (h d m) (p d m) (varpi d)) ≤
      (p d m + 1) * (6 * varpi d + 1 + 19 * p d m) ∧
    (m ≤ 25000 → p d m ≤ 28) := by
  have H := original_critical_strip_planeDim_le_manuscript_matrix_nullity K d m hs
  refine ⟨H,?_,?_,original_graph_column_count_closed_upper _ _ _,?_⟩
  · intro hN
    apply Nat.le_antisymm _ (space_lower _ _ _)
    rw [original_plane_tri_eq_binomial, original_ten_equal_jetLength_binomial]
    exact H.trans hN
  · rw [original_Coble_manuscript_constraint_row_count, Nat.add_comm 1]
  · intro hm
    have st : EPI.Sextic.Strip d m :=
      ⟨Int.natCast_nonneg _, by exact_mod_cast hs.1, hs.2⟩
    have hp := st.p_bounds (by exact_mod_cast hm)
    rw [(original_critical_strip_parameters d m hs).1]
    omega

end EPIPaperISexticProj.E0AlgebraicSpecialization
