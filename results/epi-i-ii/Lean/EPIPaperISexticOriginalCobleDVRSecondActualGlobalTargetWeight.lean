import EPIPaperISexticOriginalCobleDVRSecondActualEulerCanonicalCellWeight
import EPIPaperISexticOriginalCobleWCanonicalActualFramedPolynomialCells

/-! The actual finite-cell branch weight with the target frame
chosen by the same now-global physical atlas. No b/hb or polynomial
chart hypothesis remains in this twenty-contact statement. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev p : Cell.{u} := (ULift.up 1,ULift.up 0)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))

theorem original_coble_actual_global_target_finite_cell_weight_all_twenty
    (d t : ℕ)
    (m : originalCobleDVRSecondExtendingSource K (v K) t ⟶
      originalCobleDVRSecondExtendingTarget K (v K) d (d/6)) :
    ∀ i : ActualE0BranchIndex, (branchParameter K)^t ∣
      branchSeriesMap K (originalCobleEulerAllBranchParameter K i)
        (originalCobleActualWPolynomialReadback K (v K) d t
          (originalCobleWCanonicalActualFramedPolynomialCell K d t p) ((AW K).map m)) := by
  let P₀ : OriginalCobleActualWPolynomialFrameChart K (v K) d t :=
    originalCobleWCanonicalActualFramedPolynomialCell K d t p
  have hP : P₀.affine.inv ≫ P₀.U.ι = originalCobleDVRSecondActualEulerPolynomialCell K 1 0 :=
    original_Coble_W_canonical_actual_framed_polynomial_cell_arrow K d t p
  exact original_coble_actual_Euler_framed_finite_chart_weight_all_twenty K d t P₀ hP m

end EPIPaperISexticProj.E0AlgebraicSpecialization
