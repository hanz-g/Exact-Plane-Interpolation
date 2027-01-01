import EPIPaperISexticOriginalCobleDVRSecondActualGlobalTargetWeight
import EPIPaperISexticOriginalCobleOldWeightedSpaceMembership

/-! Test the box on the literal, already audited canonical finite
poly readback itself; the twenty divisibilities are exactly the
statement of the existing true all-marked weight theorem. Avoid
transporting an arbitrary polynomial equality across dependent
native geometry. This leaf does not discharge the separate box. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev p : Cell.{u} := (ULift.up 1,ULift.up 0)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))

theorem original_Coble_actual_extending_literal_weighted_space_of_box
    (d t h : ℕ)
    (m : originalCobleDVRSecondExtendingSource K (v K) t ⟶
      originalCobleDVRSecondExtendingTarget K (v K) d (d/6)) :
    let F : WChartRing K := originalCobleActualWPolynomialReadback K (v K) d t
      (originalCobleWCanonicalActualFramedPolynomialCell K d t p) ((AW K).map m)
    F ∈ coefficientBox K h (d/6) →
      F ∈ OriginalCobleOldWeightedPolynomialSpace K h (d/6) t := by
  dsimp only
  intro hBox
  exact ⟨hBox, original_coble_actual_global_target_finite_cell_weight_all_twenty K d t m⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
