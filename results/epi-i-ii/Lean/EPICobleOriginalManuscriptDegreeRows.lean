import EPIPaperICobleWeightedPolynomialSubspace
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Coeff

/-! Literal degree excess rows in §13.2: for each outer coefficient
z^j, kill the ordinary X-coefficients h+1,...,h+2(p−j).
The dependent row set has exactly p(p+1) elements. -/
noncomputable section
namespace EPI.CobleWeightedPolynomialSubspace
open EPIPaperI.CobleWBranchSeries EPI.ProductTwistCoefficientBox
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

abbrev OriginalGraphDegreeRowIndex (p : ℕ) :=
  Σ j : Fin (p+1), Fin (2*(p-j.val))

def originalGraphDegreeRowsLinear (h p : ℕ) :
    WChartRing K →ₗ[K] (OriginalGraphDegreeRowIndex p → K) :=
  LinearMap.pi (fun a =>
    (Polynomial.lcoeff K (h+1+a.2.val)).comp
      ((Polynomial.lcoeff (K[X]) a.1.val).restrictScalars K))

theorem original_graph_degree_rows_readback (h p : ℕ) (G : WChartRing K)
    (a : OriginalGraphDegreeRowIndex p) :
    originalGraphDegreeRowsLinear K h p G a = (G.coeff a.1.val).coeff (h+1+a.2.val) := rfl

theorem original_graph_degree_rows_zero_on_box (h p : ℕ) (G : WChartRing K)
    (hG : G ∈ coefficientBox K h p) :
    originalGraphDegreeRowsLinear K h p G = 0 := by
  funext a
  change (G.coeff a.1.val).coeff (h+1+a.2.val) = 0
  exact hG (h+1+a.2.val) a.1.val (Or.inl (by omega))

theorem original_graph_degree_row_count (p : ℕ) :
    Fintype.card (OriginalGraphDegreeRowIndex p) = p*(p+1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ = ∑ i ∈ Finset.range (p+1), 2*(p-i) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => 2*(p-i)) (p+1)
    _ = p*(p+1) := by
      rw [← Finset.mul_sum]
      have h : (∑ i ∈ Finset.range (p+1), (p-i)) = ∑ i ∈ Finset.range (p+1), i := by
        simpa only [Nat.add_sub_cancel] using (Finset.sum_range_reflect (fun i : ℕ => i) (p+1))
      calc
        _ = (∑ i ∈ Finset.range (p+1), i)*2 := by rw [h,mul_comm]
        _ = p*(p+1) := by rw [Finset.sum_range_id_mul_two,Nat.add_sub_cancel,Nat.mul_comm]

end EPI.CobleWeightedPolynomialSubspace
