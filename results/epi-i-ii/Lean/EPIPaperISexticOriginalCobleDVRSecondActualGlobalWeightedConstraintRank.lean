import EPIPaperISexticOriginalCobleDVRSecondActualGlobalWProductReadback
import EPIPaperISexticOriginalCobleDVRSecondWeightedPolynomialConstraintRank

/-! The genuine same original Coble extending generic Hom is bounded
by the literal twenty-weighted polynomial rectangle with no supplied
chart, marking, frame or product hypothesis. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev j := (originalCobleDVRSecondGenericOpen K (v K)).ι
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev G (d t : ℕ) := (A K t).restrict (j K) ⟶ (B K d).restrict (j K)

theorem original_coble_actual_global_generic_rank_le_twenty_weighted_constraints
    (d t h : ℕ) (degree : (h : ℤ)=6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)) :
    letI := originalCobleExtendingGenericFractionModule K (v K) d (d/6) t
    FiniteDimensional (FractionRing (PowerSeries K)) (G K d t) ∧
      Module.finrank (FractionRing (PowerSeries K)) (G K d t) ≤
        Module.finrank K (originalCobleWeightedPolynomialConstraintSpace K d t h) :=
  original_coble_actual_generic_rank_le_weighted_polynomial_constraints K (v K) d t h
    (originalCobleActualGlobalWProductChartReadback K d t h degree)
    (original_coble_actual_global_W_readback_branch_orders K d t h degree)

end EPIPaperISexticProj.E0AlgebraicSpecialization
