import EPIPaperICriticalProperRelativeGlue
import EPIPaperICriticalOriginalRelativeAffineWeightedTopSections

/-! On the genuine full-DVR glued projection, its named weighted ideal
restricts along its own left chart to the exact affine ideal that contracts
to the original fat-point powers. This does not change the family to its
second fibre or assert any trivialization away from X₀. -/
namespace EPIPaperI.CriticalOriginalProperRelativeWeightedLeftHandoff
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeWeightedPullback
open EPIPaperI.CriticalProperRelativeBaseCover
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalActualRelativeAffineReesGlobalSections
open EPIPaperI.CriticalOriginalRelativeAffineWeightedTopSections
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev originalProperRelativeWeighted (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    (originalRelativeTwoOpenGlued p hp).IdealSheafData :=
  (originalProjectiveWeightedBase p n).comap (originalRelativeTwoOpenProjection p hp)

theorem original_proper_full_DVR_weighted_actual_left_eq (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    (originalProperRelativeWeighted p hp n).comap (originalRelativeTwoOpenLeft p hp) =
      originalAffineReesWeightedIdeal p n := by
  have h : originalRelativeTwoOpenLeft p hp ≫ originalRelativeTwoOpenProjection p hp =
      projection p ≫ xZeroParameterization (Base k) :=
    originalRelativeTwoOpen_left_over_plane p hp
  change ((originalProjectiveWeightedBase p n).comap
    (originalRelativeTwoOpenProjection p hp)).comap (originalRelativeTwoOpenLeft p hp) = _
  rw [← Scheme.IdealSheafData.comap_comp, h, Scheme.IdealSheafData.comap_comp,
    original_projective_weighted_base_on_same_X0, originalAffineWeightedBase,
    originalAffineReesWeightedIdeal]

theorem original_proper_full_DVR_weighted_actual_left_coeff (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (F : Plane k) :
    actualTopCoeff p F ∈ ((originalProperRelativeWeighted p hp n).comap
      (originalRelativeTwoOpenLeft p hp)).sections ⊤ ↔ F ∈ ∏ j : Fin 10, (mark p j) ^ n j := by
  rw [original_proper_full_DVR_weighted_actual_left_eq]
  exact original_full_DVR_affine_weighted_top_coeff_iff p hp n F

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedLeftHandoff
