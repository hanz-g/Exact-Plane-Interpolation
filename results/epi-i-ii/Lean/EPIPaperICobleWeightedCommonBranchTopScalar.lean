import EPIPaperICobleWeightedCommonBranchTopCoefficient

/-! Read each exact coefficient of the weighted homogeneous leading
polynomial, keeping the real radial, slope and frame-unit factors.
This is the scalar input to both original contacts of (13.4). -/
namespace EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedActualCoefficientClasses
open EPIPaperI.CobleWBranchSeries
open EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped Polynomial BigOperators
noncomputable section
set_option autoImplicit false
universe u v
variable (K : Type v) [Field K]

theorem weighted_constant_homogeneous_graph_coeff
    (r s : K) (t : ℕ) (b : ℕ → K) (k : ℕ) (hk : 2*k ≤ t) :
    (homogeneousWeightLift (Polynomial.C r) (Polynomial.X*Polynomial.C s)
      t (fun j => Polynomial.C (b j))).coeff k =
      b k*r^(t-2*k)*s^k := by
  rw [homogeneousWeightLift_as_graph_sum]
  have hm (j : ℕ) : Polynomial.C (b j) *
      ((Polynomial.C r)^(t-2*j)*(Polynomial.X*Polynomial.C s)^j) =
      Polynomial.C (b j*r^(t-2*j)*s^j)*Polynomial.X^j := by
    rw [mul_pow]
    calc
      _ = (Polynomial.C (b j)*((Polynomial.C r)^(t-2*j)*(Polynomial.C s)^j))*Polynomial.X^j := by ring
      _ = _ := by rw [←map_pow,←map_pow,←map_mul,←map_mul, mul_assoc]
  simp_rw [hm,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    exact ite_eq_right (Ne.symm hj)

variable {R : Type u} [CommRing R]
theorem weighted_common_branch_ring_top_coefficient_at_k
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
    (hRep : coeff-homogeneousWeightLift radius oldEq t b ∈ weightIdeal radius oldEq (t+1))
    (k : ℕ) (hk : 2*k ≤ t) :
    let E := branchLocalPointEval K a D hD
    E ↑unit * (PowerSeries.coeff t (branchSeriesMap K a P)).coeff k =
      E (q (b k))*(E ↑rad)^(t-2*k)*(E ↑slope)^k := by
  let E := branchLocalPointEval K a D hD
  have h := congrArg (fun x : K[X] => x.coeff k)
    (weighted_common_branch_ring_top_coefficient K a D hD q radius oldEq coeff P t b
      rad slope unit hR hS hCoeff hWeight hRep)
  change (Polynomial.C (E ↑unit)*PowerSeries.coeff t (branchSeriesMap K a P)).coeff k =
    (homogeneousWeightLift (Polynomial.C (E ↑rad)) (Polynomial.X*Polynomial.C (E ↑slope))
      t (fun j => Polynomial.C (E (q (b j))))).coeff k at h
  rw [Polynomial.coeff_C_mul,weighted_constant_homogeneous_graph_coeff K (E ↑rad) (E ↑slope)
    t (fun j => E (q (b j))) k hk] at h
  exact h

end
end EPIPaperI.CobleWeightedPowerSeriesReadback
