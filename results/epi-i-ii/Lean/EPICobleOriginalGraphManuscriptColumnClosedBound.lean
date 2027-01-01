import EPICobleOriginalGraphManuscriptColumns
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
/-! Closed-form column bound in the literal statement of
Proposition 13.1. This is the symbolic summation only. -/
namespace EPI.CobleWeightedPolynomialSubspace
open scoped BigOperators
set_option autoImplicit false

theorem original_graph_column_count_closed_upper (h p w : ℕ) :
    Fintype.card (OriginalGraphColumnIndex h p w)≤(p+1)*(6*w+1+19*p) := by
  calc
    _ ≤ ∑ j : Fin (p+1), (6*w+38*j.val+1) :=
      original_graph_column_count_upper h p w
    _ = ∑ j ∈ Finset.range (p+1), (6*w+38*j+1) :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ => 6*w+38*j+1) (p+1)
    _ = ∑ j ∈ Finset.range (p+1), ((6*w+1)+38*j) := by
      apply Finset.sum_congr rfl
      intro j _
      omega
    _ = (p+1)*(6*w+1)+19*((∑ j ∈ Finset.range (p+1), j)*2) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul,← Finset.mul_sum]
      ring
    _ = (p+1)*(6*w+1+19*p) := by
      rw [Finset.sum_range_id_mul_two,Nat.add_sub_cancel]
      ring

end EPI.CobleWeightedPolynomialSubspace
