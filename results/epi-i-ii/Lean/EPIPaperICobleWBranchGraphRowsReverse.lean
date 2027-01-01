import EPIPaperICobleWBranchGraphRows

/-! Converse branch-weight readback for the literal original graph
rows, in the same actual y and z polynomial coordinates. -/
noncomputable section
namespace EPIPaperI.CobleWBranchSeries
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

theorem original_branch_series_weight_of_graph_row_orders
    (a : K) (p t : ℕ) (rows : Fin (p+1) → K[X])
    (hr : ∀ j : Fin (p+1), (Polynomial.X-Polynomial.C a)^(t-2*j.val) ∣ rows j) :
    (branchParameter K)^t ∣ branchSeriesMap K a (originalGraphExpandedPolynomial K p rows) := by
  rw [originalGraphExpandedPolynomial,map_sum]
  apply Finset.dvd_sum
  intro j _
  let w := branchParameter K
  let theta := branchTheta K
  let G : K[X] →+* BranchSeries K :=
    (branchSeriesMap K a).comp (Polynomial.C : K[X] →+* WChartRing K)
  have hG : G (Polynomial.X-Polynomial.C a) = w := by
    change branchSeriesMap K a (Polynomial.C (Polynomial.X-Polynomial.C a)) = _
    rw [map_sub]
    exact branchSeriesMap_Y_sub K a
  obtain ⟨s,hs⟩ := hr j
  have hRow : G (rows j) = w^(t-2*j.val)*G s := by
    rw [hs,map_mul,map_pow,hG]
  have hEq : branchSeriesMap K a (Polynomial.C (rows j) * (Z K-(Y K)^2)^j.val) =
      w^(t-2*j.val+2*j.val)*(G s*theta^j.val) := by
    rw [map_mul,map_pow,branchSeriesMap_Z_sub_square K a]
    change G (rows j)*(theta*w^2)^j.val = _
    rw [hRow,mul_pow,← pow_mul,pow_add]
    rw [mul_comm (theta^j.val) (w^(2*j.val))]
    exact mul_mul_mul_comm _ _ _ _
  exact (pow_dvd_pow w (by omega : t ≤ t-2*j.val+2*j.val)).trans ⟨G s*theta^j.val,hEq⟩

end EPIPaperI.CobleWBranchSeries
