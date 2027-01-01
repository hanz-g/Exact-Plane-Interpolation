import EPIPaperIIChordProjection

/-! Quantitative transport in degree one and above with the improved scale. -/

namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]
variable {K : Type*} [Field K] [CharZero K]

section
/-! A smaller explicit threshold for the two adjacent plane systems. -/
def threshold (ι : Type*) [Fintype ι] (Mr Ms a δ : ℝ) :=
  max (Ms/a) (max (Mr + 1) (seamError ι/δ))

variable [Nonempty ι]

theorem dominates {Mr Ms a δ : ℝ} (hδ : 0 < δ) :
    threshold ι Mr Ms a δ ≤ incomingThreshold ι Mr Ms a δ := by
  have hs := seam_error_ge_one (ι := ι)
  exact max_le_max le_rfl (max_le_max (by linarith)
    (div_le_div_of_nonneg_right (by linarith) hδ.le))

theorem threshold_exact (m : α → ℕ) (n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    {X : Set (α ⊕ Unit → ℝ)} {Y : Set (ι → ℝ)}
    {Mr Ms a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hr : threshold ι Mr Ms a δ ≤ radius (realOrders (Sum.elim m n)))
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
  obtain ⟨hS,hM,hδ'⟩ := show
      Ms / a ≤ _ ∧ Mr + 1 ≤ _ ∧ seamError ι / δ ≤ _ from
    ⟨(max_le_iff.mp hr).1,max_le_iff.mp (max_le_iff.mp hr).2⟩
  change a ≤ radius (tailBlock (unitOrder (realOrders (Sum.elim m n)))) at hw
  rw [normalized_block_size] at hw
  have hsize := (div_le_iff₀ ha).mp hS
  rw [mul_comm] at hsize
  have hm' := hy n hn (hsize.trans ((le_div_iff₀ hR).mp hw)) hb
  intro D
  have ho : ∀ j : ℕ, j = k ∨ j = k+1 →
      genericExact K (Sum.elim m (fun _ : Unit => j)) (D+1) := by
    intro j hj
    have hj' : 0 < j := by omega
    have p := positive_blocks m (fun _ : Unit => j) hm (fun _ => hj')
    obtain ⟨h,g⟩ := replacement m n hm hn hk hj
    have hg := le_of_mul_le_mul_left (g.trans ((div_le_iff₀ hδ).mp hδ')) hR
    exact hx _ p ((show Mr ≤ radius (realOrders (Sum.elim m n)) - 1 by linarith).trans h)
      (hu _ (normalize_positive (positive_orders _ p)) hg) D
  have hl := hm' (k-1)
  rw [Nat.sub_add_cancel hp] at hl
  exact generic_replacement m n D hk hl (hm' k) (ho k (.inl rfl)) (fun _ => ho _ (.inr rfl))
end

section
/-! Compact transport in Paper II, Theorem B, with the stated lower bound on scale. -/
variable [Nonempty ι]

theorem projected {X : Set (α ⊕ Unit → ℝ)} {Y : Set (ι → ℝ)}
    {Z : Set (α ⊕ ι → ℝ)} {Mr Ms a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hx : exactThroughout K X Mr) (hy : exactThroughout K Y Ms)
    (hw : ∀ z ∈ Z, a ≤ collapse z (.inr ()))
    (hu : ∀ z ∈ Z, holdsTube X δ (collapse z))
    (hb : ∀ z ∈ Z, peelBlock z ∈ Y) :
    exactThroughout K Z (threshold ι Mr Ms a δ) := by
  intro f
  have h : f = Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  rw [h]
  intro hf hr hz
  exact threshold_exact (f ∘ Sum.inl) (f ∘ Sum.inr)
    (fun i => hf (.inl i)) (fun i => hf (.inr i)) ha hδ hr hx hy
    (hw _ hz) (hu _ hz) (hb _ hz)


variable {X : Set (α ⊕ Unit → ℝ)} {Y : Set (ι → ℝ)}

theorem compact (hx : asymptoticCone K X) (hy : asymptoticCone K Y)
    {Z : Set (α ⊕ ι → ℝ)} (hz : IsCompact Z) (he : Z ⊆ gluedCone X Y) :
    ∃ A : Set (α ⊕ Unit → ℝ), IsCompact A ∧ A ⊆ X ∧
    ∃ Mr Ms a δ : ℝ, 0 < a ∧ 0 < δ ∧
      exactThroughout K A Mr ∧ exactThroughout K (peelBlock '' Z) Ms ∧
      (∀ z ∈ Z, a ≤ collapse z (.inr ())) ∧
      (∀ z ∈ Z, holdsTube A δ (collapse z)) ∧
      exactThroughout K Z (threshold ι Mr Ms a δ) := by
  obtain ⟨A,hA,hAX,Mr,Ms,a,δ,ha,hδ,hMr,hMs,w,g,_⟩ := transported_compact hx hy hz he
  exact ⟨A,hA,hAX,Mr,Ms,a,δ,ha,hδ,hMr,hMs,w,g,
    projected ha hδ hMr hMs w g (fun _ h => Set.mem_image_of_mem _ h)⟩
end

end
end BiranII.Chord
