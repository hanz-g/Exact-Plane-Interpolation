import BiranIIMetric
import BiranIISeamDist

/-! The outer inverse and the distance to each integral replacement. -/
namespace BiranII
noncomputable section
variable {α ι : Type*} [Fintype α] [Fintype ι]

def headBlock (v : α ⊕ ι → ℝ) := v ∘ Sum.inl
def tailBlock (v : α ⊕ ι → ℝ) := v ∘ Sum.inr
def collapse (v : α ⊕ ι → ℝ) : α ⊕ Unit → ℝ :=
  Sum.elim (headBlock v) (fun _ => radius (tailBlock v))
def shifted (v : α ⊕ ι → ℝ) (j : ℝ) : α ⊕ Unit → ℝ :=
  Sum.elim (headBlock v) (fun _ => j)

theorem split_radius (v : α ⊕ ι → ℝ) :
    radius v ^ 2 = radius (headBlock v) ^ 2 + radius (tailBlock v) ^ 2 := by
  rw [radius_sq,radius_sq,radius_sq,Fintype.sum_sum_type]
  rfl

theorem outer_radius (v : α ⊕ Unit → ℝ) :
    radius v ^ 2 = radius (headBlock v)^2 + v (.inr ())^2 := by
  rw [split_radius,radius_sq (tailBlock v)]
  simp [tailBlock]

theorem collapse_radius (v : α ⊕ ι → ℝ) : radius (collapse v) = radius v := by
  apply (sq_eq_sq₀ (radius_nonneg _) (radius_nonneg _)).mp
  rw [outer_radius,split_radius v]
  rfl

theorem shifted_radius (v : α ⊕ ι → ℝ) (j : ℝ) :
    radius (collapse v - shifted v j) = |j-radius (tailBlock v)| := by
  apply (sq_eq_sq₀ (radius_nonneg _) (abs_nonneg _)).mp
  rw [outer_radius,sq_abs,radius_sq]
  have h : headBlock (collapse v - shifted v j) = 0 := by
    funext i
    change v (.inl i)-v (.inl i) = 0
    rw [sub_self]
  rw [h]
  simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,zero_add]
  exact (sub_sq_comm _ _)

theorem shifted_distance [Nonempty ι] (m : α → ℕ) (n : ι → ℕ) {k j : ℕ}
    (hc : critical (jetLength n) k) (hj : j = k ∨ j = k+1) :
    radius (collapse (realOrders (Sum.elim m n)) -
      realOrders (Sum.elim m (fun _ : Unit => j))) ≤ seamError ι := by
  have e : realOrders (Sum.elim m (fun _ : Unit => j)) =
      shifted (realOrders (Sum.elim m n)) (j:ℝ) := by
    funext i
    cases i <;> rfl
  rw [e,shifted_radius]
  exact critical_distance n hc j hj
end
end BiranII
