import BiranIIProjections

/-! Exact estimates at both adjacent replacement orders. -/
namespace BiranII
noncomputable section
variable {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι]

def incomingThreshold (ι : Type*) [Fintype ι] (Mr Ms a δ : ℝ) :=
  max (Ms / a) (max (Mr + seamError ι) (2 * seamError ι / δ))

theorem near_orders {S : Type*} [Fintype S] {x y : S → ℝ}
    (hx : 0 < radius x) (hy : 0 < radius y) {c δ M : ℝ}
    (hδ : 0 < δ) (h : radius (x-y) ≤ c)
    (hr : max (M+c) (2*c/δ) ≤ radius x) :
    M ≤ radius y ∧ radius (unitOrder x-unitOrder y) ≤ δ := by
  have a := (abs_le.mp ((radius_sub x y).trans h)).2
  have b := (max_le_iff.mp hr).1
  have d := (div_le_iff₀ hδ).mp (max_le_iff.mp hr).2
  refine ⟨by linarith,?_⟩
  apply le_of_mul_le_mul_left _ hx
  exact (scaled_chord x y hx hy).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans d)

theorem block_estimate (m : α → ℕ) (n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    {k j : ℕ} (hc : critical (jetLength n) k) (hj : j = k ∨ j = k+1)
    {Mr Ms a δ : ℝ} (hδ : 0 < δ)
    (hr : incomingThreshold ι Mr Ms a δ ≤ radius (realOrders (Sum.elim m n))) :
    let z := realOrders (Sum.elim m (fun _ : Unit => j))
    Mr ≤ radius z ∧
      radius (collapse (unitOrder (realOrders (Sum.elim m n))) - unitOrder z) ≤ δ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hk := critical_positive (n := n) ⟨i,hn i⟩ hc
  have hj' : 0 < j := by omega
  have hx := orders_radius _ (positive_blocks m n hm hn)
  have hy := orders_radius _ (positive_blocks m (fun _ : Unit => j) hm (fun _ => hj'))
  dsimp only
  rw [normalized_collapse]
  refine near_orders ?_ hy hδ (shifted_distance m n hc hj) ?_
  · rw [collapse_radius];exact hx
  · rw [collapse_radius];exact (max_le_iff.mp hr).2

theorem incoming_estimate (m : α → ℕ) (n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    {Mr Ms a δ : ℝ} (ha : 0 < a)
    (hw : a ≤ collapse (unitOrder (realOrders (Sum.elim m n))) (.inr ()))
    (hr : incomingThreshold ι Mr Ms a δ ≤ radius (realOrders (Sum.elim m n))) :
    Ms ≤ radius (realOrders n) := by
  have hx := orders_radius _ (positive_blocks m n hm hn)
  change a ≤ radius (tailBlock (unitOrder (realOrders (Sum.elim m n)))) at hw
  rw [normalized_block_size] at hw
  have d := (div_le_iff₀ ha).mp (max_le_iff.mp hr).1
  rw [mul_comm] at d
  exact d.trans ((le_div_iff₀ hx).mp hw)
end
end BiranII
