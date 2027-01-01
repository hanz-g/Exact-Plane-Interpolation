import EPIPaperISexticOriginalCobleDVRSecondWProductChartRank
import EPIPaperISexticOriginalCobleDVRSecondExtendingImageConstraintRank
import EPIPaperICobleWeightedPolynomialSubspace
import EPIPaperISexticOriginalCobleActualEulerCoframeFieldScale

/-! The actual extending generic fibre dimension is bounded by the
specific original weighted polynomial constraint space, not just the
whole rectangle. Here the exact W chart data and actual branch-order
statement are interfaces to the respective true geometry theorems. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ProductTwistLaurentBounds EPI.CobleWeightedPolynomialSubspace
open EPIPaperI.CobleWBranchSeries EPI.ProductTwistCoefficientBox
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev j := (originalCobleDVRSecondGenericOpen K v).ι
private abbrev G (d t : ℕ) := (A K v t).restrict (j K v) ⟶ (B K v d).restrict (j K v)
abbrev originalCobleWeightedPolynomialConstraintSpace (d t h : ℕ) :=
  weightedPolynomialSubspace K (originalCobleEulerAllBranchParameter K) h (d/6) t

theorem original_coble_actual_generic_rank_le_weighted_polynomial_constraints
    (d t h : ℕ) (p : OriginalCobleDVRSecondWProductChartReadback K v d t h)
    (hBranch : ∀ (m : A K v t ⟶ B K v d) (i : ActualE0BranchIndex),
      (branchParameter K)^t ∣ branchSeriesMap K (originalCobleEulerAllBranchParameter K i)
        (p.at00 ((AW K v).map m))) :
    letI := originalCobleExtendingGenericFractionModule K v d (d/6) t
    FiniteDimensional (FractionRing (PowerSeries K)) (G K v d t) ∧
      Module.finrank (FractionRing (PowerSeries K)) (G K v d t) ≤
        Module.finrank K (originalCobleWeightedPolynomialConstraintSpace K d t h) := by
  let S := originalCobleWeightedPolynomialConstraintSpace K d t h
  have hS : FiniteDimensional K S :=
    weightedPolynomialSubspace_finite K (originalCobleEulerAllBranchParameter K) h (d/6) t
  have hW := originalCoble_extending_actual_W_finite_and_dimension_bound_of_chart_readback K v d t h p
  refine original_coble_actual_generic_rank_le_extending_image_constraint K v d t
    S hS hW.1 p.at00 p.at00_injective ?_
  intro m
  refine (mem_weightedPolynomialSubspace_iff K (originalCobleEulerAllBranchParameter K) h (d/6) t _).mpr
    ⟨?_,hBranch m⟩
  intro i j hij
  let s := (AW K v).map m
  exact product_twist_coeff_zero_of_outside (p.at00 s) (p.atYInfinity s) (p.atZInfinity s) h (d/6)
    (p.horizontal_matches s) (p.vertical_matches s) hij

end EPIPaperISexticProj.E0AlgebraicSpecialization
