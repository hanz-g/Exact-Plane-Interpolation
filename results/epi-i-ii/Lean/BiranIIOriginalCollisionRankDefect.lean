import BiranIICollisionRank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The two printed all-degree collision bounds have precisely the
same defect. Once the original native kernel bound is known, rank-nullity
and the two exhausted degree totals give the literal cokernel statement,
the rank defect, and maximal rank under either same-sign comparison.
No new rank estimate is used. -/
namespace BiranII.OriginalCollisionRankDefect
open Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem actual_original_collision_equal_kernel_cokernel_defect
    {k V Z : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup Z] [Module k Z] [FiniteDimensional k V] [FiniteDimensional k Z]
    (L : V →ₗ[k] Z) (h c : ℕ → ℕ) (s : ℕ)
    (hV : ∑ j ∈ Finset.range s, h j = finrank k V)
    (hZ : ∑ j ∈ Finset.range s, c j = finrank k Z)
    (hK : finrank k (ker L) ≤ ∑ j ∈ Finset.range s, (h j-c j)) :
    finrank k (Z ⧸ range L) ≤ ∑ j ∈ Finset.range s, (c j-h j) ∧
      (∑ j ∈ Finset.range s, (h j-c j)) - finrank k (ker L) =
        (∑ j ∈ Finset.range s, (c j-h j)) - finrank k (Z ⧸ range L) ∧
      (∑ j ∈ Finset.range s, (h j-c j)) - finrank k (ker L) =
        finrank k (range L) - ∑ j ∈ Finset.range s, min (h j) (c j) ∧
      ((∀ j < s, h j ≤ c j) ∨ (∀ j < s, c j ≤ h j) →
        finrank k (range L) = min (finrank k V) (finrank k Z)) := by
  have hA : (∑ j ∈ Finset.range s, (h j-c j)) + (∑ j ∈ Finset.range s, min (h j) (c j)) =
      finrank k V := by
    rw [← Finset.sum_add_distrib,← hV]
    apply Finset.sum_congr rfl
    intro j _
    omega
  have hB : (∑ j ∈ Finset.range s, (c j-h j)) + (∑ j ∈ Finset.range s, min (h j) (c j)) =
      finrank k Z := by
    rw [← Finset.sum_add_distrib,← hZ]
    apply Finset.sum_congr rfl
    intro j _
    omega
  have hR := L.finrank_range_add_finrank_ker
  have hQ := (range L).finrank_quotient_add_finrank
  refine ⟨by omega,by omega,by omega,?_⟩
  rintro (hComp|hComp)
  · have hZero : ∑ j ∈ Finset.range s, (h j-c j) = 0 :=
      Finset.sum_eq_zero (fun j hj => Nat.sub_eq_zero_of_le (hComp j (Finset.mem_range.mp hj)))
    have hKer : finrank k (ker L) = 0 := by omega
    have hRank : finrank k (range L) = finrank k V := by omega
    rw [hRank,min_eq_left (by omega)]
  · have hZero : ∑ j ∈ Finset.range s, (c j-h j) = 0 :=
      Finset.sum_eq_zero (fun j hj => Nat.sub_eq_zero_of_le (hComp j (Finset.mem_range.mp hj)))
    have hCoker : finrank k (Z ⧸ range L) = 0 := by omega
    have hRank : finrank k (range L) = finrank k Z := by omega
    rw [hRank,min_eq_right (by omega)]

end
end BiranII.OriginalCollisionRankDefect
