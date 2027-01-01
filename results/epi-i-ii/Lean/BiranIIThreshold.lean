import BiranIIMargin
import BiranIIFinitePlane

/-! Every-degree statement at the explicit transport threshold. -/
namespace BiranII
noncomputable section
variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι]

def exactThroughout (K : Type*) [Field K] (X : Set (ι → ℝ)) (M : ℝ) : Prop :=
  ∀ n : ι → ℕ, (∀ i, 0 < n i) → M ≤ radius (realOrders n) →
    unitOrder (realOrders n) ∈ X → ∀ D : ℕ, genericExact K n (D+1)

def holdsTube (X : Set (ι → ℝ)) (δ : ℝ) (x : ι → ℝ) : Prop :=
  ∀ y ∈ positiveSphere ι, radius (x-y) ≤ δ → y ∈ X

variable [CharZero K] [Nonempty ι]

theorem threshold_exact (m : α → ℕ) (n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    {X : Set (α ⊕ Unit → ℝ)} {Y : Set (ι → ℝ)}
    {Mr Ms a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hr : incomingThreshold ι Mr Ms a δ ≤ radius (realOrders (Sum.elim m n)))
    (hx : exactThroughout K X Mr) (hy : exactThroughout K Y Ms)
    (hw : a ≤ collapse (unitOrder (realOrders (Sum.elim m n))) (.inr ()))
    (hu : holdsTube X δ (collapse (unitOrder (realOrders (Sum.elim m n)))))
    (hb : peelBlock (unitOrder (realOrders (Sum.elim m n))) ∈ Y) :
    ∀ D : ℕ, genericExact K (Sum.elim m n) (D+1) := by
  obtain ⟨k,hk⟩ := critical_exists (jetLength n)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hp := critical_positive (n := n) ⟨i,hn i⟩ hk
  have hR := orders_radius _ (positive_blocks m n hm hn)
  rw [normalized_peel hR] at hb
  have hm' := hy n hn (incoming_estimate m n hm hn ha hw hr) hb
  intro D
  have ho : ∀ j : ℕ, j = k ∨ j = k+1 →
      genericExact K (Sum.elim m (fun _ : Unit => j)) (D+1) := by
    intro j hj
    have hj' : 0 < j := by omega
    have p := positive_blocks m (fun _ : Unit => j) hm (fun _ => hj')
    obtain ⟨h,g⟩ := block_estimate m n hm hn hk hj hδ hr
    exact hx _ p h (hu _ (normalize_positive (positive_orders _ p)) g) D
  have hl := hm' (k-1)
  rw [Nat.sub_add_cancel hp] at hl
  exact generic_replacement m n D hk hl (hm' k) (ho k (.inl rfl)) (fun _ => ho _ (.inr rfl))
end
end BiranII
