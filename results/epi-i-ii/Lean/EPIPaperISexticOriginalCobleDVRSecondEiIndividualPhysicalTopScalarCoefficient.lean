import EPIPaperISexticOriginalCobleDVRSecondEiCommonWChartCoefficient
import EPIPaperISexticOriginalCobleDVRSecondEiWeightedOrderEveryChartActualCubic
import EPIPaperICobleWeightedBranchTopMonomialCoefficient

/-! Exact top coefficient with a calibrated nonzero field scale, not fixed to H^d. This allows the one structural plane-cut scalar ell_d multiplied by H^d, still the same actual branch and weighted symbol. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeAmbientHomCoefficientOverlap
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped AlgebraicGeometry Polynomial BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K v
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev C (i : Fin 10) (d t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d (d/6) t

theorem original_coble_actual_Ei_individual_physical_top_scalar_coefficient
    (i : Fin 10) (d t : ℕ) (r : C K v i d t) (P₀ : P K v d t)
    (a h R : K) (hh : h≠0) (D : H K) (hD : branchPointEval K a D≠0)
    (g : Spec (CommRingCat.of (L K D)) ⟶ r.chart.A.val.toScheme)
    (rad slope unit : (L K D)ˣ)
    (m : A K v t ⟶ B K v d)
    (b : ℕ → Γ(S₂ K v,r.chart.A.val))
    (hb : originalCobleActualEiWeightedLocalCoefficient K v i d (d/6) t m r -
      homogeneousWeightLift r.chart.radius r.chart.oldEquation t b ∈
        weightIdeal r.chart.radius r.chart.oldEquation (t+1))
    (hR : originalCobleActualEiCommonWChartRingMap K D r.chart.A.val g r.chart.radius =
      algebraMap (H K) (L K D) (Y K-Polynomial.C (Polynomial.C a))*↑rad)
    (hS : originalCobleActualEiCommonWChartRingMap K D r.chart.A.val g r.chart.oldEquation =
      algebraMap (H K) (L K D) (Z K-(Y K)^2)*↑slope)
    (hCoeff : originalCobleActualEiCommonWChartRingMap K D r.chart.A.val g
        (originalCobleActualEiWeightedLocalCoefficient K v i d (d/6) t m r) =
      ↑unit * algebraMap (H K) (L K D)
        (originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m)))
    (hRad : branchLocalPointEval K a D hD ↑rad = R)
    (hSlope : branchLocalPointEval K a D hD ↑slope = 1)
    (hUnit : branchLocalPointEval K a D hD ↑unit = h⁻¹) :
    ∀ k : Fin (t/2+1),
      (PowerSeries.coeff t (branchSeriesMap K a
          (originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m)))).coeff k.val =
        h * branchLocalPointEval K a D hD
          (originalCobleActualEiCommonWChartRingMap K D r.chart.A.val g (b k.val)) * R^(t-2*k.val) := by
  let φ := originalCobleActualEiCommonWChartRingMap K D r.chart.A.val g
  let F := originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m)
  let c := originalCobleActualEiWeightedLocalCoefficient K v i d (d/6) t m r
  have hd : d=d%6+6*(d/6) := (Nat.mod_add_div d 6).symm
  have hW := original_coble_actual_extending_weighted_order_on_every_chart_with_its_own_cubic
    K v i d (d/6) (d%6) t hd m r
  have hT := weighted_common_branch_ring_top_coefficient K a D hD φ r.chart.radius
    r.chart.oldEquation c F t b rad slope unit hR hS hCoeff hW hb
  change Polynomial.C (branchLocalPointEval K a D hD ↑unit) *
      PowerSeries.coeff t (branchSeriesMap K a F) =
    homogeneousWeightLift (Polynomial.C (branchLocalPointEval K a D hD ↑rad))
      (Polynomial.X*Polynomial.C (branchLocalPointEval K a D hD ↑slope)) t
      (fun j => Polynomial.C (branchLocalPointEval K a D hD (φ (b j)))) at hT
  rw [hRad,hSlope,hUnit] at hT
  intro k
  have hk : 2*k.val≤t := by omega
  simpa only [pow_one] using
    weighted_branch_top_physical_coefficient K h R 1 t k.val hh hk
      (PowerSeries.coeff t (branchSeriesMap K a F)) (fun j => branchLocalPointEval K a D hD (φ (b j)))
      (by simpa only [pow_one] using hT)
end EPIPaperISexticProj.E0AlgebraicSpecialization
