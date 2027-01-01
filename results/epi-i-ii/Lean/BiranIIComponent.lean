import BiranIIFilterRows

/-! Each graded part of the special kernel injects into the simultaneous
    intersection. Dimensions telescope in finite ranges; an arbitrary
    cutoff retains the unsampled high-order tail explicitly. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  (F : ∀ j, V →ₗ[K] Layer K j) (J : ∀ j, Layer K j →ₗ[K] Z)
  (g : ∀ j, Layer K j ≃ₗ[K] Layer K j) {j q : ℕ}

theorem graded_le (h : j < q) :
    (ker (rowTests F J g q) ⊓ orderFlag F j).map (F j) ≤
      initialSpace F j ⊓ movedKernel J g j := by
  rintro _ ⟨x,⟨hx,hu⟩,rfl⟩
  exact ⟨⟨x,hu,rfl⟩, (test_value F J g q x).mp hx j h⟩

theorem meet_value (h : transverse (initialSpace F j) (movedKernel J g j)) :
    finrank K (initialSpace F j ⊓ movedKernel J g j : Submodule K (Layer K j)) =
    outerSize F j - innerSize J j := by
  unfold transverse at h
  rw [h]
  unfold outerSize innerSize codim movedKernel
  rw [LinearEquiv.finrank_map_eq]
  have a := (symbolKernel J j).finrank_le
  omega

variable [FiniteDimensional K V]

def lost (q j : ℕ) := finrank K (ker (rowTests F J g q) ⊓ orderFlag F j : Submodule K V)

theorem lost_step (h : j < q) (e : transverse (initialSpace F j) (movedKernel J g j)) :
    lost F J g q j ≤ lost F J g q (j+1) + (outerSize F j - innerSize J j) := by
  have a := image_kernel (F j) (ker (rowTests F J g q) ⊓ orderFlag F j)
  rw [inf_assoc,← show orderFlag F (j+1) = orderFlag F j ⊓ ker (F j) from rfl] at a
  have b := Submodule.finrank_mono (graded_le F J g h)
  rw [meet_value F J g e] at b
  unfold lost
  omega

theorem lost_sum (h : ∀ i < q, transverse (initialSpace F i) (movedKernel J g i))
    {a : ℕ} (ha : a ≤ q) :
    finrank K (ker (rowTests F J g q)) ≤
      lost F J g q a + ∑ j ∈ Finset.range a, (outerSize F j - innerSize J j) := by
  induction a with
  | zero => rw [lost,orderFlag,inf_eq_left.mpr le_top,Finset.range_zero,Finset.sum_empty,add_zero]
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have u := lost_step F J g ha (h a ha)
    have v := ih (Nat.le_of_succ_le ha)
    omega

theorem special_filter (h : ∀ i < q, transverse (initialSpace F i) (movedKernel J g i)) :
    finrank K (ker (rowTests F J g q)) ≤
      finrank K (orderFlag F q) + ∑ j ∈ Finset.range q, (outerSize F j - innerSize J j) :=
  (lost_sum F J g h le_rfl).trans (Nat.add_le_add_right (Submodule.finrank_mono inf_le_right) _)

end
end BiranII
