import EPIPaperICobleWeightedPowerSeriesReadback
import EPIPaperICobleWBranchSeries

/-! Thin local ring transfer of actual weighted order along a common
W localization. The actual scheme comparison supplies the unit
relation; the coefficient argument uses only these literal ring maps. -/
noncomputable section
namespace EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWBranchSeries
open scoped Polynomial
set_option autoImplicit false
universe u v
variable {R : Type u} [CommRing R] (K : Type v) [Field K]

theorem branchLocalized_radius_factor (a : K) (D : WChartRing K)
    (hD : branchPointEval K a D ≠ 0) (rad : (Localization.Away D)ˣ) :
    (branchSeriesMap_on_away K a D hD)
        (algebraMap (WChartRing K) (Localization.Away D) (Y K-Polynomial.C (Polynomial.C a))*↑rad) =
      branchParameter K*(branchSeriesMap_on_away K a D hD) (↑rad : Localization.Away D) := by
  rw [map_mul,branchSeriesMap_on_away_eq,branchSeriesMap_Y_sub]

theorem branchLocalized_slope_factor (a : K) (D : WChartRing K)
    (hD : branchPointEval K a D ≠ 0) (slope : (Localization.Away D)ˣ) :
    (branchSeriesMap_on_away K a D hD)
        (algebraMap (WChartRing K) (Localization.Away D) (Z K-(Y K)^2)*↑slope) =
      (branchParameter K)^2*(branchTheta K*(branchSeriesMap_on_away K a D hD)
        (↑slope : Localization.Away D)) := by
  let e : Localization.Away D →+* BranchSeries K := branchSeriesMap_on_away K a D hD
  let W : BranchSeries K := branchParameter K
  let T : BranchSeries K := branchTheta K
  change e (algebraMap (WChartRing K) (Localization.Away D) (Z K-(Y K)^2)*↑slope) =
    W^2*(T*e (↑slope : Localization.Away D))
  have hZ : e (algebraMap (WChartRing K) (Localization.Away D) (Z K-(Y K)^2)) = T*W^2 := by
    exact (branchSeriesMap_on_away_eq K a D hD _).trans (branchSeriesMap_Z_sub_square K a)
  rw [map_mul,hZ]
  exact (congrArg (fun z : BranchSeries K => z*e (↑slope : Localization.Away D))
    (mul_comm T (W^2))).trans (mul_assoc _ _ _)

theorem weighted_common_branch_ring_transfer
    (a : K) (D : WChartRing K) (hD : branchPointEval K a D ≠ 0)
    (q : R →+* Localization.Away D) (radius oldEq coeff : R)
    (P : WChartRing K) (t : ℕ)
    (rad slope unit : (Localization.Away D)ˣ)
    (hR : q radius = algebraMap (WChartRing K) (Localization.Away D)
      (Y K-Polynomial.C (Polynomial.C a))*↑rad)
    (hS : q oldEq = algebraMap (WChartRing K) (Localization.Away D)
      (Z K-(Y K)^2)*↑slope)
    (hCoeff : q coeff = ↑unit * algebraMap (WChartRing K) (Localization.Away D) P)
    (hWeight : coeff ∈ weightIdeal radius oldEq t) :
    (branchParameter K)^t ∣ branchSeriesMap K a P := by
  let e : Localization.Away D →+* BranchSeries K := branchSeriesMap_on_away K a D hD
  let φ : R →+* BranchSeries K := e.comp q
  let u₀ : BranchSeries K := e (↑rad : Localization.Away D)
  let v₀ : BranchSeries K := branchTheta K * e (↑slope : Localization.Away D)
  have hu : φ radius = PowerSeries.X*u₀ := by
    change e (q radius) = _
    rw [hR]
    exact branchLocalized_radius_factor K a D hD rad
  have hv : φ oldEq = PowerSeries.X^2*v₀ := by
    change e (q oldEq) = _
    rw [hS]
    exact branchLocalized_slope_factor K a D hD slope
  have hz : (PowerSeries.X : BranchSeries K)^t ∣ φ coeff :=
    powerSeries_X_pow_dvd_of_mem_weight φ radius oldEq u₀ v₀ hu hv t coeff hWeight
  change (PowerSeries.X : BranchSeries K)^t ∣ e (q coeff) at hz
  rw [hCoeff,map_mul,branchSeriesMap_on_away_eq] at hz
  exact ((unit.isUnit.map e).dvd_mul_left).mp hz

end EPIPaperI.CobleWeightedPowerSeriesReadback
