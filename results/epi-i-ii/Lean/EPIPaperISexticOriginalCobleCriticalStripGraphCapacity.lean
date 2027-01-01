import EPIPaperISexticOriginalCobleActualUniversalPlaneDimGenericHom
import EPIPaperISexticOriginalCobleActualExtendingGraphCapacity
import EPICobleManuscriptCriticalStripArithmetic

/-! Original critical-strip intermediate rank bound, retaining signed u. Paper I §13.3–13.4: the
genuine universal generic ten-point system dimension is at most the opposite graph-row
coefficient capacity before imposing the paired contact equations. This is an actual same-family
bound, not the final Proposition 13.1 matrix certificate. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPIShared.ActualAtSitesMatrix BiranII EPI.CobleManuscriptArithmetic
open scoped AlgebraicGeometry Polynomial BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
theorem original_coble_critical_strip_planeDim_le_opposite_graph_capacity
    (d m : ℕ) (hx : 0≤x d m) (hr : 0<r d m) (hr2 : 0<r2 d m) :
    planeDim (fun _ : Fin 10 => m) (universalGenericMarks K (ι := Fin 10)) (d+1) ≤
      ∑ j : Fin (p d m+1),
        (h d m+2*(p d m-j.val)+1-20*((u d m-2*(j.val : ℤ)).toNat)) := by
  obtain ⟨hh,hm,ht,hN,_,_,_,_,_⟩ := original_critical_strip_arithmetic d m hx hr hr2
  obtain ⟨hFin,hRank⟩ := original_coble_actual_generic_rank_le_opposite_graph_capacity
    K d (t d m) (h d m) (p d m) (u d m) hh ht hN
  exact (original_coble_universal_planeDim_le_actual_generic_Hom K
    (originalCobleDVRActualEulerCechArc K) d m (t d m) hm hFin).trans hRank

end EPIPaperISexticProj.E0AlgebraicSpecialization
