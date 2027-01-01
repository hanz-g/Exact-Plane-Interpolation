import EPIPaperICriticalOriginalProperRelativeWeightedClosedLeftCartesian

/-! Actual scheme factor of the unchanged weighted closed immersion to
original D₊X₀. This geometric comparison is independent of module-flattening
or the proof of the closed scalar. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeBaseCover
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedLeftCartesian

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra
variable (p : Marks k) (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)

local notation "U" => XZeroOpen (Base k)
local notation "π" => originalRelativeTwoOpenProjection p hp
local notation "J" => actualWeightedOnProperRelative p hp n

def original_weighted_closed_factors_to_X0 : (J).subscheme ⟶ (U).toScheme :=
  (original_actual_weighted_closed_to_left p hp n ≫ projection p) ≫
    (projectiveXZeroAffineIso (Base k)).hom

theorem original_weighted_closed_factors_to_X0_comp :
    original_weighted_closed_factors_to_X0 p hp n ≫ (U).ι = (J).subschemeι ≫ π := by
  have hx : (projectiveXZeroAffineIso (Base k)).hom ≫ (U).ι = properBaseLeft k :=
    projectiveXZeroAffineIso_hom_over_actual_plane (Base k)
  unfold original_weighted_closed_factors_to_X0
  rw [Category.assoc, hx, Category.assoc,
    ← originalRelativeTwoOpen_left_over_plane p hp, ← Category.assoc,
    original_actual_weighted_closed_to_left_comp p hp n]

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
