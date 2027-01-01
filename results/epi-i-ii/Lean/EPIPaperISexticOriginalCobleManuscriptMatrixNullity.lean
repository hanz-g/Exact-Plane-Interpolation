import EPIPaperISexticOriginalCobleManuscriptConstraintMatrix
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The matrix itself (not merely an abstract finite-dimensional
constraint map) has the exact nullity used in the manuscript.
This allows a rank certificate for the literal row/column matrix
to discharge the original planeExact conclusion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Matrix LinearMap Module EPI.CobleWeightedPolynomialSubspace
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_Coble_manuscript_constraint_matrix_mulVecLin
    (h p t w : ℕ) (u₀ : ℤ) :
    (originalCobleManuscriptConstraintMatrix K h p t w u₀).mulVecLin =
      originalCobleManuscriptConstraintLinear K h p t w u₀ := by
  apply LinearMap.ext
  intro v
  exact original_Coble_manuscript_constraint_matrix_mulVec K h p t w u₀ v

theorem original_Coble_manuscript_matrix_rank_add_nullity
    (h p t w : ℕ) (u₀ : ℤ) :
    (originalCobleManuscriptConstraintMatrix K h p t w u₀).rank +
      Module.finrank K (LinearMap.ker (originalCobleManuscriptConstraintLinear K h p t w u₀)) =
      Fintype.card (OriginalGraphColumnIndex h p w) := by
  rw [← Matrix.finrank_range_mulVecLin,original_Coble_manuscript_constraint_matrix_mulVecLin,
    finrank_range_add_finrank_ker,Module.finrank_fintype_fun_eq_card]

theorem original_Coble_manuscript_matrix_nullity_of_rank
    (h p t w : ℕ) (u₀ : ℤ) :
    Module.finrank K (LinearMap.ker (originalCobleManuscriptConstraintLinear K h p t w u₀)) =
      Fintype.card (OriginalGraphColumnIndex h p w) -
        (originalCobleManuscriptConstraintMatrix K h p t w u₀).rank := by
  have hEq := original_Coble_manuscript_matrix_rank_add_nullity K h p t w u₀
  omega

end EPIPaperISexticProj.E0AlgebraicSpecialization
