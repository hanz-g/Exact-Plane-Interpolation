import EPIPaperICriticalOriginalRelativeGluedProjectionProper
import EPIPaperICriticalOriginalProjectivePlaneProper

/-! The same genuine glued projective scheme is proper over the original
power-series DVR. Its left restriction is the actual existing structural
map used to define the mod-t² square, without changing the full family. -/
namespace EPIPaperI.CriticalOriginalProperRelativeFamilyOverDVR
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwoOpenOverlap
open EPIPaperI.CriticalProperRelativeBaseCover
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalRelativeGluedProjectionProper
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev originalProperRelativeToDVR (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    originalRelativeTwoOpenGlued p hp ⟶ Spec (CommRingCat.of (Base k)) :=
  originalRelativeTwoOpenProjection p hp ≫ Proj.toSpecCoeff (planeGrading (Base k))

theorem original_proper_relative_family_isProper_over_DVR (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    IsProper (originalProperRelativeToDVR p hp) := by
  let _ : IsProper (originalRelativeTwoOpenProjection p hp) :=
    original_relative_two_open_projection_isProper p hp
  let _ : IsProper (Proj.toSpecCoeff (planeGrading (Base k))) :=
    original_projective_plane_to_coefficient_isProper (Base k)
  change IsProper (originalRelativeTwoOpenProjection p hp ≫ Proj.toSpecCoeff (planeGrading (Base k)))
  infer_instance

theorem original_proper_relative_left_exact_DVR_arrow (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    originalRelativeTwoOpenLeft p hp ≫ originalProperRelativeToDVR p hp = originalReesToDVR p := by
  change originalRelativeTwoOpenLeft p hp ≫
    originalRelativeTwoOpenProjection p hp ≫ Proj.toSpecCoeff (planeGrading (Base k)) = _
  rw [← Category.assoc, originalRelativeTwoOpen_left_over_plane, Category.assoc]
  exact congrArg (fun f : AffinePlane (Base k) ⟶ Spec (CommRingCat.of (Base k)) =>
    projection p ≫ f) (xZeroParameterization_over_base (Base k))

end
end EPIPaperI.CriticalOriginalProperRelativeFamilyOverDVR
