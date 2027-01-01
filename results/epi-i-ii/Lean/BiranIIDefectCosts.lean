import BiranIIFullRows

/-! Sharp one-centre inequality with arbitrary defects, directly from
    the finite collision estimate at k+1. No vanishing assumption. -/
namespace BiranII
open Module
noncomputable section
variable {K V Z ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Z] [Module K Z] (F : ∀ j, V →ₗ[K] Layer K j)
  (J : ∀ j, Layer K j →ₗ[K] Z)

theorem initial_loss_cap [FiniteDimensional K Z] (k : ℕ) :
    (∑ j ∈ Finset.range k, (outerSize F j - innerSize J j)) +
    finrank K (previous J k) ≤ tri k := by
  rw [← inner_sum,← sum_ceiling,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have a := outer_ceiling F i
  have b := inner_ceiling J i
  omega

variable [Fintype ι] (n : ι → ℕ) (p : ι → K × K)

def bubbleExcess (k : ℕ) := jetLength n - finrank K (previous (layerAt n p) (k+1))

theorem seam_increment (k : ℕ) :
    (innerSize (layerAt n p) k : ℤ) =
      jetLength n - (tri k : ℤ) + planeDim n p k - bubbleExcess n p k := by
  have h := symbol_step (layerAt n p) k
  have e := previous_size n p k
  have b := (previous (layerAt n p) (k+1)).finrank_le
  rw [target_dimension] at b
  unfold bubbleExcess
  omega

theorem defect_estimate [FiniteDimensional K V] (k : ℕ) :
    ((finrank K (orderFlag F (k+1)) +
      ∑ j ∈ Finset.range (k+1), (outerSize F j - innerSize (layerAt n p) j) : ℕ) : ℤ) ≤
      max ((finrank K (orderFlag F k) : ℤ) - ((jetLength n : ℤ) - tri k) +
        bubbleExcess n p k)
        ((finrank K (orderFlag F (k+1)) : ℤ) + planeDim n p k) := by
  rw [Finset.sum_range_succ]
  have a := initial_loss_cap F (layerAt n p) k
  have b := previous_size n p k
  have c := initial_step F k
  have d := seam_increment n p k
  omega

end
end BiranII
