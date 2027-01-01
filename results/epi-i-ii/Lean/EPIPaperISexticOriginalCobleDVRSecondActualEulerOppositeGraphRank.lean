import EPIPaperISexticOriginalCobleDVRSecondActualGlobalWeightedConstraintRank
import EPIPaperISexticOriginalCobleOppositeGraphCapacityRank

/-! Actual original extending generic fibre rank is bounded by
the opposite graph-row degree capacities (13.5). The exact W and
branch chart comparison and native target frame edges have been
separated from the linear opposite transform. Additional paired
leading coefficient equations are not claimed here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry Polynomial BigOperators
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev j := (originalCobleDVRSecondGenericOpen K (v K)).ι
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev G (d t : ℕ) := (A K t).restrict (j K) ⟶ (B K d).restrict (j K)

theorem original_coble_actual_Euler_generic_finrank_le_opposite_graph_capacity
    (d t h p : ℕ) (u₀ : ℤ)
    (degree : (h : ℤ)=6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ))
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=d/6+20*h) :
    letI := originalCobleExtendingGenericFractionModule K (v K) d (d/6) t
    FiniteDimensional (FractionRing (PowerSeries K)) (G K d t) ∧
      Module.finrank (FractionRing (PowerSeries K)) (G K d t) ≤
        ∑ j : Fin (p+1), (h+2*(p-j.val)+1-20*((u₀-2*(j.val : ℤ)).toNat)) := by
  obtain ⟨hFin,hRank⟩ := original_coble_actual_global_generic_rank_le_twenty_weighted_constraints
    K d t h degree
  exact ⟨hFin,hRank.trans (original_Coble_old_constraint_finrank_le_opposite_graph_row_capacity
    K h (d/6) p t u₀ ht hN)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
