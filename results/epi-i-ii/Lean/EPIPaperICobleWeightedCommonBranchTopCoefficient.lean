import EPIPaperICobleWeightedCommonBranchRingTransfer
import EPIPaperICobleWeightedResidueVectorOverlap

/-! Exact leading coefficient of the actual weighted common-chart
transfer, strengthening the earlier divisibility-only result.
The residue of every native coefficient/unit is evaluated at the
same physical localized branch point. -/
namespace EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWBranchSeries
open EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped Polynomial BigOperators
noncomputable section
set_option autoImplicit false
universe u v
variable {R : Type u} [CommRing R] (K : Type v) [Field K]

def branchLocalPointEval (a : K) (D : WChartRing K) (hD : branchPointEval K a D ≠ 0) :
    Localization.Away D →+* K :=
  IsLocalization.Away.lift (S := Localization.Away D) (g := branchPointEval K a) D (isUnit_iff_ne_zero.mpr hD)

theorem branchLocalPointEval_polynomial (a : K) (D : WChartRing K)
    (hD : branchPointEval K a D ≠ 0) (p : WChartRing K) :
    branchLocalPointEval K a D hD (algebraMap (WChartRing K) (Localization.Away D) p) =
      branchPointEval K a p :=
  IsLocalization.Away.lift_eq (S := Localization.Away D) (g := branchPointEval K a) D
    (isUnit_iff_ne_zero.mpr hD) p

theorem branchSeriesMap_on_away_constantCoeff (a : K) (D : WChartRing K)
    (hD : branchPointEval K a D ≠ 0) :
    (PowerSeries.constantCoeff (R := K[X])).comp (branchSeriesMap_on_away K a D hD) =
      Polynomial.C.comp (branchLocalPointEval K a D hD) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers D)
  apply RingHom.ext
  intro p
  change PowerSeries.constantCoeff ((branchSeriesMap_on_away K a D hD)
    (algebraMap (WChartRing K) (Localization.Away D) p)) =
    Polynomial.C (branchLocalPointEval K a D hD (algebraMap (WChartRing K) (Localization.Away D) p))
  rw [branchSeriesMap_on_away_eq,branchLocalPointEval_polynomial]
  exact RingHom.congr_fun (branchSeriesMap_constantCoeff K a) p

private theorem coeff_mul_at_first_weight (n : ℕ) (x f : BranchSeries K)
    (h : (branchParameter K)^n ∣ f) :
    PowerSeries.coeff n (x*f) = PowerSeries.constantCoeff x * PowerSeries.coeff n f := by
  obtain ⟨g,hg⟩ := h
  change f=(PowerSeries.X : BranchSeries K)^n*g at hg
  rw [hg,show x*((PowerSeries.X : BranchSeries K)^n*g) = PowerSeries.X^n*(x*g) by ac_rfl]
  simp only [PowerSeries.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul]

theorem weighted_common_branch_ring_top_coefficient
    (a : K) (D : WChartRing K) (hD : branchPointEval K a D ≠ 0)
    (q : R →+* Localization.Away D) (radius oldEq coeff : R)
    (P : WChartRing K) (t : ℕ) (b : ℕ → R)
    (rad slope unit : (Localization.Away D)ˣ)
    (hR : q radius = algebraMap (WChartRing K) (Localization.Away D)
      (Y K-Polynomial.C (Polynomial.C a))*↑rad)
    (hS : q oldEq = algebraMap (WChartRing K) (Localization.Away D)
      (Z K-(Y K)^2)*↑slope)
    (hCoeff : q coeff = ↑unit * algebraMap (WChartRing K) (Localization.Away D) P)
    (hWeight : coeff ∈ weightIdeal radius oldEq t)
    (hRep : coeff-homogeneousWeightLift radius oldEq t b ∈ weightIdeal radius oldEq (t+1)) :
    let E := branchLocalPointEval K a D hD
    Polynomial.C (E ↑unit) * PowerSeries.coeff t (branchSeriesMap K a P) =
      homogeneousWeightLift (Polynomial.C (E ↑rad)) (Polynomial.X * Polynomial.C (E ↑slope))
        t (fun k => Polynomial.C (E (q (b k)))) := by
  let E := branchLocalPointEval K a D hD
  let e : Localization.Away D →+* BranchSeries K := branchSeriesMap_on_away K a D hD
  let φ : R →+* BranchSeries K := e.comp q
  let u₀ : BranchSeries K := e (↑rad : Localization.Away D)
  let v₀ : BranchSeries K := branchTheta K * e (↑slope : Localization.Away D)
  have hu : φ radius = PowerSeries.X*u₀ := by
    change e (q radius)=_
    rw [hR]
    exact EPIPaperI.CobleWeightedPowerSeriesReadback.branchLocalized_radius_factor K a D hD rad
  have hv : φ oldEq = PowerSeries.X^2*v₀ := by
    change e (q oldEq)=_
    rw [hS]
    exact EPIPaperI.CobleWeightedPowerSeriesReadback.branchLocalized_slope_factor K a D hD slope
  let A : BranchSeries K := branchSeriesMap K a P
  have hOrder : (branchParameter K)^t ∣ A :=
    weighted_common_branch_ring_transfer K a D hD q radius oldEq coeff P t rad slope unit
      hR hS hCoeff hWeight
  have hMap (x : Localization.Away D) :
      PowerSeries.constantCoeff (e x) = Polynomial.C (E x) :=
    RingHom.congr_fun (branchSeriesMap_on_away_constantCoeff K a D hD) x
  have hEq : φ coeff=e (↑unit : Localization.Away D)*A := by
    change e (q coeff)=_
    rw [hCoeff,map_mul,branchSeriesMap_on_away_eq]
  have hCoeffL : PowerSeries.coeff t (φ coeff) =
      Polynomial.C (E (↑unit : Localization.Away D)) * PowerSeries.coeff t A :=
    (congrArg (fun x : BranchSeries K => PowerSeries.coeff t x) hEq).trans
      ((coeff_mul_at_first_weight K t (e (↑unit : Localization.Away D)) A hOrder).trans
        (congrArg (fun x : K[X] => x * PowerSeries.coeff t A) (hMap (↑unit : Localization.Away D))))
  have hL : PowerSeries.coeff t (φ coeff) =
      homogeneousWeightLift (PowerSeries.constantCoeff u₀) (PowerSeries.constantCoeff v₀)
        t (fun j => PowerSeries.constantCoeff (φ (b j))) :=
    powerSeries_coeff_eq_weighted_symbol φ radius oldEq u₀ v₀ hu hv t b coeff hRep
  have hRad : PowerSeries.constantCoeff u₀ = Polynomial.C (E (↑rad : Localization.Away D)) :=
    hMap _
  have hSlope : PowerSeries.constantCoeff v₀ = Polynomial.X * Polynomial.C (E (↑slope : Localization.Away D)) := by
    rw [show v₀ = branchTheta K * e (↑slope : Localization.Away D) from rfl,
      map_mul,PowerSeries.constantCoeff_C,hMap]
  have hb : (fun k => PowerSeries.constantCoeff (φ (b k))) =
      (fun k => Polynomial.C (E (q (b k)))) := funext fun k => hMap (q (b k))
  have hRhs : homogeneousWeightLift (PowerSeries.constantCoeff u₀) (PowerSeries.constantCoeff v₀)
      t (fun j => PowerSeries.constantCoeff (φ (b j))) =
      homogeneousWeightLift (Polynomial.C (E ↑rad)) (Polynomial.X * Polynomial.C (E ↑slope))
        t (fun j => Polynomial.C (E (q (b j)))) := by rw [hRad,hSlope,hb]
  exact hCoeffL.symm.trans (hL.trans hRhs)

end
end EPIPaperI.CobleWeightedPowerSeriesReadback
