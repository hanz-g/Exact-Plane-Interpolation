import EPIPaperISexticOriginalCobleDVRSecondEiCommonWChartCoefficient
import EPIPaperICobleWeightedCommonBranchRingTransfer

/-! The true branch weighted order transfers to the actual W framed
coefficient. Geometric hypotheses are the literal common-arrow
diagram and the two normalized local radial/slope identities.
The frame unit is obtained from the actual native comparison. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open EPI.ActualNativeGlobalFramePullbackCoefficient EPI.ActualNativeAmbientHomCoefficientOverlap
open EPI.ActualAffineChartGlobalCoordinates
open EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev C (i : Fin 10) (d t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d (d/6) t
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev H := WChartRing K
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev wProj := w K v ≫ c K v
private abbrev L (D : H K) := Localization.Away D


open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedPowerSeriesReadback
theorem original_coble_actual_weighted_Ei_coefficient_gives_W_branch_order
    (i : Fin 10) (d t : ℕ) (r : C K v i d t) (P₀ : P K v d t)
    (a : K) (D : H K) (hD : branchPointEval K a D ≠ 0)
    (g₀ : Spec (CommRingCat.of (L K D)) ⟶ r.chart.A.val.toScheme)
    (h : g₀ ≫ r.chart.A.val.ι =
      originalCobleWPolynomialCommonRefinementArrow K D P₀.affine ≫ (P₀.U.ι ≫ wProj K v))
    (rad slope : (L K D)ˣ)
    (hR : originalCobleActualEiCommonWChartRingMap K D r.chart.A.val g₀ r.chart.radius =
      algebraMap (H K) (L K D) (EPIPaperI.CobleWBranchSeries.Y K - Polynomial.C (Polynomial.C a)) * ↑rad)
    (hS : originalCobleActualEiCommonWChartRingMap K D r.chart.A.val g₀ r.chart.oldEquation =
      algebraMap (H K) (L K D) (EPIPaperI.CobleWBranchSeries.Z K - (EPIPaperI.CobleWBranchSeries.Y K)^2) * ↑slope)
    (m : A K v t ⟶ B K v d)
    (hWeight : ambientNativeHomFrameCoefficient m r.chart.A.val r.sourceFrame r.targetFrame ∈
      weightIdeal r.chart.radius r.chart.oldEquation t) :
    (branchParameter K)^t ∣
      branchSeriesMap K a (originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m)) := by
  obtain ⟨c,hc⟩ := original_coble_actual_Ei_and_W_chart_coefficients_same_common_refinement
    K v i d t r P₀ D g₀ h
  exact weighted_common_branch_ring_transfer K a D hD
    (originalCobleActualEiCommonWChartRingMap K D r.chart.A.val g₀)
    r.chart.radius r.chart.oldEquation
    (ambientNativeHomFrameCoefficient m r.chart.A.val r.sourceFrame r.targetFrame)
    (originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m))
    t rad slope c hR hS (hc m) hWeight

end EPIPaperISexticProj.E0AlgebraicSpecialization
