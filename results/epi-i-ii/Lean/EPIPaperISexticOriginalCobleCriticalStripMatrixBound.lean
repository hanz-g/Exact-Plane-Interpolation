import EPIPaperISexticOriginalCobleActualManuscriptMatrixViaNamedCell
import EPIPaperISexticOriginalCobleActualExtendingHomPhysicalPairRowsZero
import EPIPaperISexticOriginalCobleCriticalStripNamedHomIso
import EPIPaperISexticOriginalCobleActualUniversalPlaneDimGenericHom
import EPIPaperISexticOriginalCobleManuscriptMatrixNullity
import EPICobleOriginalCriticalStripSquareDomain

/- Paper I, Proposition 13.1. The graph-matrix bound on the entire open critical strip.
   In particular the hypothesis PairCondition is discharged for the very same
   extending Hom, W chart and ten-pair indexing. No rank is assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPIShared.ActualAtSitesMatrix BiranII EPI.CobleManuscriptArithmetic
open scoped AlgebraicGeometry Polynomial BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_critical_strip_planeDim_le_manuscript_matrix_nullity
    (d m : ℕ) (hs : originalCriticalStripSquare d m) :
    planeDim (fun _ : Fin 10 => m) (universalGenericMarks K (ι := Fin 10)) (d+1) ≤
      Module.finrank K (LinearMap.ker (originalCobleManuscriptConstraintMatrix
        K (h d m) (p d m) (t d m) (varpi d) (u d m)).mulVecLin) := by
  obtain ⟨hx, hr, hr2⟩ := original_critical_strip_square_hypotheses d m hs
  obtain ⟨_, hm, ht, hN, hNum, _, _, _, _⟩ := original_critical_strip_arithmetic d m hx hr hr2
  rw [original_Coble_manuscript_constraint_matrix_mulVecLin]
  obtain ⟨E⟩ := original_Coble_critical_strip_actual_named_rank_iso K d m hx hr hr2
  have hp : CobleNamedRankScope.PairCondition K d (t d m) (h d m) (p d m)
      (varpi d) (u d m) ht hN :=
    original_Coble_actual_extending_Hom_physical_pair_rows_zero
      K d (t d m) (h d m) (p d m) (u d m) ht hN
  obtain ⟨hFin,hRank⟩ := original_coble_actual_generic_rank_le_manuscript_matrix_via_named_cell
    K d (t d m) (h d m) (p d m) (varpi d) (u d m) ht hN hNum E hp
  exact (original_coble_universal_planeDim_le_actual_generic_Hom K
    (originalCobleDVRActualEulerCechArc K) d m (t d m) hm hFin).trans hRank
end EPIPaperISexticProj.E0AlgebraicSpecialization
