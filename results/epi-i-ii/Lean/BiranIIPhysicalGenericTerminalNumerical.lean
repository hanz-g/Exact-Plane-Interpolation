import BiranIICorners
/-! Transport the β, γ and codimension data to the prescribed values. The remaining numerical
bound is the generic upper estimate. -/
namespace BiranII.PhysicalGenericTerminalNumerical
open scoped BigOperators
set_option autoImplicit false
universe w
theorem actual_physical_terminal_numeric_transport
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (H : Finset ι → ℤ) (c cTrue : ι → ℤ)
    (β₀ γ₀ β γ ℓ : ι → ℕ) (d r : ℕ)
    (hLocal : ∀ i, ℓ i = β i ∧ β i = β₀ i ∧ γ i = γ₀ i ∧ c i = cTrue i)
    (hCorner : bestCorner H cTrue Finset.univ ∅ ((d : ℤ) - ∑ i, (β i : ℤ)))
    (hUpper : r ≤ d) :
    (∀ i, ℓ i = β₀ i ∧ γ i = γ₀ i) ∧
    ∃ u : ℤ, bestCorner H c Finset.univ ∅ u ∧
      (d : ℤ) = u + ∑ i, (β₀ i : ℤ) ∧
      (r : ℤ) ≤ u + ∑ i, (β₀ i : ℤ) := by
  have hCost : c = cTrue := funext (fun i => (hLocal i).2.2.2)
  have hSum : (∑ i, (β i : ℤ)) = ∑ i, (β₀ i : ℤ) :=
    Finset.sum_congr rfl (fun i _ => congrArg (fun n : ℕ => (n : ℤ)) (hLocal i).2.1)
  refine ⟨fun i => ⟨(hLocal i).1.trans (hLocal i).2.1,(hLocal i).2.2.1⟩,
    (d : ℤ) - ∑ i, (β₀ i : ℤ), ?_, (sub_add_cancel _ _).symm, ?_⟩
  · rw [hCost,← hSum]
    exact hCorner
  · rw [sub_add_cancel]
    exact Int.ofNat_le.mpr hUpper
end BiranII.PhysicalGenericTerminalNumerical
