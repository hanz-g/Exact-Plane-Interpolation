import BiranIIOriginalSortedCapThirtyFiveNumerical

/-! Literal sorted-coordinate assertion of Corollary 11.5; the positive
canonical pairing clause is exactly N=35 or N≥37, not N=36. -/
namespace BiranII.OriginalSortedCapThirtyFiveNumerical.Literal
open EPI.Quartet.Cluster EPI.Quartet.Asymptotic EPI.Quartet.Asymptotic.Cap
open BiranII.OriginalSortedCapThirtyFiveNumerical
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem literal_original_sorted_cap_numerical {N : ℕ} (y : Fin N → ℝ)
    (hN : 35 ≤ N) (hSq : ∑ i, y i^2 = 1)
    (hSum : Real.sqrt ((N : ℝ)-1) < ∑ i, y i) :
    let z := transform (y ∘ arrange y)
    (∀ i, 0 < y i) ∧
      (∀ j : Fin (N/4), 0 < z (.inr (j,0)) -
        (z (.inr (j,1)) + z (.inr (j,2)) + z (.inr (j,3)))) ∧
      2*(∑ j : Fin (N/4), (z (.inr (j,1)) + z (.inr (j,2)) + z (.inr (j,3)))) +
        (∑ j : Fin (N%4), z (.inl j)) < 1 ∧
      ((∑ i, z i)-3)+2 <
        (∑ j : Fin (N/4), (z (.inr (j,0)) -
          (z (.inr (j,1)) + z (.inr (j,2)) + z (.inr (j,3))))) ∧
      ((N = 35 ∨ 37 ≤ N) → 0 < (∑ i, z i)-3) :=
  original_sorted_cap_numerical y hN hSq hSum

end
end BiranII.OriginalSortedCapThirtyFiveNumerical.Literal
