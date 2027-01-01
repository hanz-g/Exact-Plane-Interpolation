import EPIPaperICobleWeightedGraphRowQuotients
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fintype.Sigma

/-! Exact original (13.1) column count. The integer u may be
negative. The positive part is taken before measuring divisor degree. -/
namespace EPI.CobleWeightedPolynomialSubspace
set_option autoImplicit false
open scoped BigOperators

abbrev originalGraphColumnCount (h p w : ℕ) (j : Fin (p+1)) : ℕ :=
  min (6*w+38*j.val) (h+2*(p-j.val))+1

abbrev OriginalGraphColumnIndex (h p w : ℕ) :=
  Σ j : Fin (p+1), Fin (originalGraphColumnCount h p w j)

theorem original_graph_column_count_exact
    (h p w : ℕ) (u₀ : ℤ) (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ))
    (j : Fin (p+1)) :
    graphRowQuotientDimension h p u₀.toNat 20 j =
      originalGraphColumnCount h p w j := by
  have hj : j.val ≤ p := Nat.lt_succ_iff.mp j.isLt
  have he : (u₀-2*(j.val : ℤ)).toNat = u₀.toNat-2*j.val := by omega
  have hInt : (h : ℤ)+2*((p-j.val : ℕ) : ℤ)-20*(u₀-2*(j.val : ℤ)) =
      (6*w+38*j.val : ℕ) := by omega
  by_cases hPos : 2*(j.val : ℤ) ≤ u₀
  · have hCast : ((u₀-2*(j.val : ℤ)).toNat : ℤ) = u₀-2*(j.val : ℤ) := by omega
    have hB : 6*w+38*j.val ≤ h+2*(p-j.val) := by omega
    rw [graphRowQuotientDimension,originalGraphColumnCount,Nat.min_eq_left hB,←he]
    omega
  · have hz : (u₀-2*(j.val : ℤ)).toNat=0 := by omega
    have hB : h+2*(p-j.val) ≤ 6*w+38*j.val := by omega
    rw [graphRowQuotientDimension,originalGraphColumnCount,Nat.min_eq_right hB,←he,hz]
    simp only [Nat.mul_zero,Nat.sub_zero]

theorem original_graph_column_count_upper (h p w : ℕ) :
    Fintype.card (OriginalGraphColumnIndex h p w) ≤
      ∑ j : Fin (p+1), (6*w+38*j.val+1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_le_sum (fun j _ => Nat.add_le_add_right (min_le_left _ _) 1)

end EPI.CobleWeightedPolynomialSubspace
