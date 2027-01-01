import EPIPaperICobleWeightedCommonBranchTopCoefficient

/-! Read a literal coefficient of the weighted top symbol as the
manuscript monomial coefficient in the transverse branch parameter.
No coefficient normalization is absorbed into a rescaled row. -/
noncomputable section
namespace EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedActualCoefficientClasses
open EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

theorem weighted_branch_top_symbol_monomial_coefficient
    (R S : K) (t k : ℕ) (hk : 2*k ≤ t) (raw : ℕ → K) :
    (homogeneousWeightLift (Polynomial.C R) (Polynomial.X*Polynomial.C S) t
      (fun j => Polynomial.C (raw j))).coeff k = raw k * R^(t-2*k) * S^k := by
  let T (j : ℕ) : K[X] := Polynomial.C (raw j) *
    ((Polynomial.C R)^(t-2*j)*(Polynomial.X*Polynomial.C S)^j)
  have hT (j : ℕ) : T j =
      Polynomial.C (raw j*R^(t-2*j)*S^j)*Polynomial.X^j := by
    simp only [T,mul_pow,map_mul,map_pow]
    ring
  rw [homogeneousWeightLift_as_graph_sum]
  change (Polynomial.lcoeff K k) (∑ j ∈ Finset.range (t/2+1), T j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply,hT,Polynomial.coeff_C_mul_X_pow]
  have hm : k ∈ Finset.range (t/2+1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem k hm]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    exact ite_eq_right (Ne.symm hj)

theorem weighted_branch_top_physical_coefficient
    (H R : K) (d t k : ℕ) (hH : H≠0) (hk : 2*k≤t)
    (F : K[X]) (raw : ℕ → K)
    (hTop : Polynomial.C ((H^d)⁻¹)*F =
      homogeneousWeightLift (Polynomial.C R) (Polynomial.X*Polynomial.C 1) t
        (fun j => Polynomial.C (raw j))) :
    F.coeff k = H^d * raw k * R^(t-2*k) := by
  have h := congrArg (fun p : K[X] => p.coeff k) hTop
  rw [Polynomial.coeff_C_mul,weighted_branch_top_symbol_monomial_coefficient K R 1 t k hk raw,
    one_pow,mul_one] at h
  calc
    _ = H^d*((H^d)⁻¹*F.coeff k) := by
      rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero d hH),one_mul]
    _ = _ := by rw [h,mul_assoc]
end EPIPaperI.CobleWeightedPowerSeriesReadback
