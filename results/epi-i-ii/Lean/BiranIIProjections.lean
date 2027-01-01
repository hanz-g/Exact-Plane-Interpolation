import BiranIISpheres

/-! Normalization commutes with the inverse of the direction map. -/
namespace BiranII
noncomputable section
variable {α ι : Type*} [Fintype α] [Fintype ι]

theorem rescale_tail (v : α ⊕ ι → ℝ) :
    tailBlock (unitOrder v) = (radius v)⁻¹ • tailBlock v := by
  funext i
  change v (.inr i) / radius v = (radius v)⁻¹ * v (.inr i)
  rw [div_eq_inv_mul]

theorem normalized_block_size (v : α ⊕ ι → ℝ) :
    radius (tailBlock (unitOrder v)) = radius (tailBlock v) / radius v := by
  rw [rescale_tail,radius_smul,abs_of_nonneg (inv_nonneg.mpr (radius_nonneg _)),div_eq_inv_mul]

theorem normalized_collapse (v : α ⊕ ι → ℝ) :
    collapse (unitOrder v) = unitOrder (collapse v) := by
  funext i
  change collapse (unitOrder v) i = collapse v i / radius (collapse v)
  rw [collapse_radius]
  rcases i with i|i
  · rfl
  · exact normalized_block_size v

theorem normalized_peel {v : α ⊕ ι → ℝ} (hv : 0 < radius v) :
    peelBlock (unitOrder v) = unitOrder (tailBlock v) := by
  funext i
  rw [peelBlock,unitOrder,normalized_block_size,unitOrder]
  change (v (.inr i) / radius v) / (radius (tailBlock v) / radius v) =
    v (.inr i) / radius (tailBlock v)
  exact div_div_div_cancel_right₀ hv.ne' _ _

omit [Fintype ι] in
theorem positive_orders (n : ι → ℕ) (hn : ∀ i, 0 < n i) :
    ∀ i, 0 < realOrders n i := fun i => Nat.cast_pos.mpr (hn i)

theorem orders_radius [Nonempty ι] (n : ι → ℕ) (hn : ∀ i, 0 < n i) :
    0 < radius (realOrders n) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact radius_pos_one i (positive_orders n hn i)

omit [Fintype α] [Fintype ι] in
theorem positive_blocks (m : α → ℕ) (n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) :
    ∀ i, 0 < Sum.elim m n i := by
  rintro (i|i)
  · exact hm i
  · exact hn i

end
end BiranII
