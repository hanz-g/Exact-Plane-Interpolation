import EPIPaperISexticOriginalCobleDVRSecondActualEulerWeightAllTwenty
import EPIPaperISexticOriginalCobleDVRSecondActualEulerFramedPolynomialCells

/-! On the literal finite original W polynomial cell, the same
canonical source and held native target frame produces actual
polynomial readback with weighted order at all twenty contacts.
The finite chart equality is no longer supplied independently. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev p : Cell.{u} := (ULift.up 1,ULift.up 0)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
theorem original_coble_actual_Euler_canonical_finite_cell_weight_all_twenty
    (d t : ℕ) (b : TargetFrames K (v K) (z K) d)
    (m : originalCobleDVRSecondExtendingSource K (v K) t ⟶
      originalCobleDVRSecondExtendingTarget K (v K) d (d/6)) :
    ∀ i : ActualE0BranchIndex, (branchParameter K)^t ∣
      branchSeriesMap K (originalCobleEulerAllBranchParameter K i)
        (originalCobleActualWPolynomialReadback K (v K) d t
          (originalCobleDVRSecondActualEulerFramedPolynomialCell K d t b p) ((AW K).map m)) := by
  let P₀ : OriginalCobleActualWPolynomialFrameChart K (v K) d t :=
    originalCobleDVRSecondActualEulerFramedPolynomialCell K d t b p
  have hP : P₀.affine.inv ≫ P₀.U.ι = originalCobleDVRSecondActualEulerPolynomialCell K 1 0 :=
    original_Coble_actual_Euler_framed_cell_arrow K d t b p
  exact original_coble_actual_Euler_framed_finite_chart_weight_all_twenty K d t P₀ hP m

end EPIPaperISexticProj.E0AlgebraicSpecialization
