import EPIPaperISexticOriginalCobleDVRSecondActualEulerHFramedOverlap
import EPIPaperISexticOriginalCobleDVRSecondActualEulerVFramedOverlap
import EPIPaperISexticOriginalCobleWCanonicalActualTargetTransitions
import EPIPaperISexticOriginalCobleDVRSecondActualEulerCanonicalCellWeight

/-! Use the one canonical genuine target frame on the actual Euler
rectangle. In particular the polynomial chart used by the Laurent
degree bounds and the twenty-mark weight is literally one and the same. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev b (d : ℕ) := originalCobleWCanonicalActualTargetFrames K d
private abbrev P (d t : ℕ) (p : Cell.{u}) :=
  originalCobleDVRSecondActualEulerFramedPolynomialCell K d t (b K d) p
private abbrev p₀ := originalActualEulerP00.{u}
private abbrev pYInf := originalActualEulerPYInfinity.{u}
private abbrev pZInf := originalActualEulerPZInfinity.{u}
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))

theorem original_coble_actual_global_target_transition_data (d : ℕ) :
    OriginalCobleWCanonicalEulerTargetTransitions (b K d) := by
  let h := original_Coble_W_canonical_actual_target_transitions K d
  exact ⟨h.vertical,h.horizontal⟩

def originalCobleActualGlobalWProductChartReadback (d t h : ℕ)
    (degree : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)) :
    OriginalCobleDVRSecondWProductChartReadback K (v K) d t h :=
  originalCobleWProductChartReadback_of_actual_framed_overlaps K (v K) d t h
    (P K d t p₀) (P K d t pYInf) (P K d t pZInf)
    (originalCobleActualEulerHorizontalFramedOverlap K d t h (b K d)
      (original_coble_actual_global_target_transition_data K d) degree)
    (originalCobleActualEulerVerticalFramedOverlap K d t (b K d)
      (original_coble_actual_global_target_transition_data K d))

theorem original_coble_actual_global_W_readback_branch_orders
    (d t h : ℕ) (degree : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ))
    (m : originalCobleDVRSecondExtendingSource K (v K) t ⟶
      originalCobleDVRSecondExtendingTarget K (v K) d (d/6)) (i : ActualE0BranchIndex) :
    (branchParameter K)^t ∣ branchSeriesMap K (originalCobleEulerAllBranchParameter K i)
      ((originalCobleActualGlobalWProductChartReadback K d t h degree).at00 ((AW K).map m)) := by
  let P₀ : OriginalCobleActualWPolynomialFrameChart K (v K) d t := P K d t p₀
  have hP : P₀.affine.inv ≫ P₀.U.ι = originalCobleDVRSecondActualEulerPolynomialCell K 1 0 :=
    original_Coble_actual_Euler_framed_cell_arrow K d t (b K d) p₀
  change (branchParameter K)^t ∣ branchSeriesMap K (originalCobleEulerAllBranchParameter K i)
    (originalCobleActualWPolynomialReadback K (v K) d t P₀ ((AW K).map m))
  exact original_coble_actual_Euler_framed_finite_chart_weight_all_twenty K d t P₀ hP m i

end EPIPaperISexticProj.E0AlgebraicSpecialization
