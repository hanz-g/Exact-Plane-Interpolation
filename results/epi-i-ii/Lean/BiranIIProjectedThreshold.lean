import BiranIIThreshold

/-! Transport for arbitrary order vectors in a projected region,
    without requiring any regularity of the two input regions. -/
namespace BiranII
noncomputable section
variable {K α ι : Type*} [Field K] [CharZero K] [Fintype α] [Fintype ι] [Nonempty ι]

theorem projected_threshold {X : Set (α ⊕ Unit → ℝ)} {Y : Set (ι → ℝ)}
    {Z : Set (α ⊕ ι → ℝ)} {Mr Ms a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hx : exactThroughout K X Mr) (hy : exactThroughout K Y Ms)
    (hw : ∀ z ∈ Z, a ≤ collapse z (.inr ()))
    (hu : ∀ z ∈ Z, holdsTube X δ (collapse z))
    (hb : ∀ z ∈ Z, peelBlock z ∈ Y) :
    exactThroughout K Z (incomingThreshold ι Mr Ms a δ) := by
  intro f
  have h : f = Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  rw [h]
  intro hf hr hz
  exact threshold_exact (f ∘ Sum.inl) (f ∘ Sum.inr)
    (fun i => hf (.inl i)) (fun i => hf (.inr i)) ha hδ hr hx hy
    (hw _ hz) (hu _ hz) (hb _ hz)

end
end BiranII
