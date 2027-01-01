import BiranIISymbols

/-! Two adjacent inner tests determine every relevant rank increment. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  (F : ∀ j, V →ₗ[K] Layer K j) (J : ∀ j, Layer K j →ₗ[K] Z)
  {k : ℕ}

theorem outer_ceiling (j : ℕ) : outerSize F j ≤ j+1 := by
  have h := (initialSpace F j).finrank_le
  rw [finrank_pi,Fintype.card_fin] at h
  exact h

theorem inner_ceiling (j : ℕ) : innerSize J j ≤ j+1 := by
  unfold innerSize codim
  rw [finrank_pi,Fintype.card_fin]
  exact Nat.sub_le _ _

theorem sum_ceiling (m : ℕ) : ∑ j ∈ Finset.range m, (j+1) = tri m := by
  induction m with
  | zero => simp [tri]
  | succ m ih => rw [Finset.sum_range_succ,ih,tri_step,add_assoc]

variable [FiniteDimensional K Z]

theorem inner_saturated (h : finrank K (previous J k) = tri k) (i : ℕ) (hi : i < k) :
    innerSize J i = i+1 := by
  by_contra hne
  have hlt : (∑ j ∈ Finset.range k, innerSize J j) < ∑ j ∈ Finset.range k, (j+1) :=
    Finset.sum_lt_sum (fun j _ => inner_ceiling J j)
      ⟨i,Finset.mem_range.mpr hi,lt_of_le_of_ne (inner_ceiling J i) hne⟩
  rw [sum_ceiling,inner_sum,h] at hlt
  exact lt_irrefl _ hlt

theorem initial_loss_zero (h : finrank K (previous J k) = tri k) :
    ∑ j ∈ Finset.range k, (outerSize F j - innerSize J j) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  rw [inner_saturated J h j (Finset.mem_range.mp hj)]
  exact Nat.sub_eq_zero_of_le (outer_ceiling F j)

end
end BiranII
