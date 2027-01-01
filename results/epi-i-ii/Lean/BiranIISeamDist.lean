import BiranIIRadius

/-! Both adjacent replacements are at most (√s+1)/2 from the block norm. -/
namespace BiranII
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem root_card_ge_one : (1:ℝ) ≤ Real.sqrt (Fintype.card ι) := by
  apply Real.le_sqrt_of_sq_le
  rw [one_pow]
  exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := ι)))

theorem seam_error_ge_one : 1 ≤ seamError ι := by
  unfold seamError
  linarith [root_card_ge_one (ι := ι)]

omit [Nonempty ι] in
theorem critical_left (n : ι → ℕ) {k : ℕ} (h : critical (jetLength n) k) :
    radius (realOrders n) < (k:ℝ)+1 := by
  have e := (critical_numeric n h).2
  have l := sum_ge_radius n
  by_contra! g
  have v := pow_le_pow_left₀ (show (0:ℝ) ≤ (k:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) k]) g 2
  linarith

theorem critical_right (n : ι → ℕ) {k : ℕ} (h : critical (jetLength n) k) :
    (k:ℝ) ≤ radius (realOrders n) + seamError ι - 1 := by
  have e := (critical_numeric n h).1
  have l := sum_le_radius n
  have a := radius_nonneg (realOrders n)
  have b := seam_error_ge_one (ι := ι)
  by_contra! g
  have v := pow_le_pow_left₀ (show (0:ℝ) ≤ radius (realOrders n) + seamError ι - 1 by
    linarith) g.le 2
  unfold seamError at b g v
  linarith [sq_nonneg (Real.sqrt (Fintype.card ι)-1)]

theorem critical_distance (n : ι → ℕ) {k : ℕ} (h : critical (jetLength n) k)
    (j : ℕ) (hj : j = k ∨ j = k+1) :
    |(j:ℝ)-radius (realOrders n)| ≤ seamError ι := by
  have l := critical_left n h
  have r := critical_right n h
  have a := seam_error_ge_one (ι := ι)
  rcases hj with rfl|rfl
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [Nat.cast_add,Nat.cast_one]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end BiranII
