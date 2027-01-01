import BiranIIRenamePlane

/-! Reindexing the entire open-cone assertion, not only a particular
    multiplicity vector. -/
namespace BiranII
noncomputable section
variable {K ι κ : Type*} [Field K]
  (e : ι ≃ κ) (X : Set (κ → ℝ))

def renamed : Set (ι → ℝ) := {x | x ∘ e.symm ∈ X}

theorem rename_continuous : Continuous (fun x : ι → ℝ => x ∘ e.symm) :=
  continuous_pi fun i => continuous_apply (e.symm i)

theorem renamed_mem {x : κ → ℝ} (hx : x ∈ X) : x ∘ e ∈ renamed e X := by
  change x ∘ e ∘ e.symm ∈ X
  simpa [Function.comp_def] using hx

variable [Fintype ι] [Fintype κ]
theorem rename_open (h : sphereOpen X) : sphereOpen (renamed e X) := by
  obtain ⟨h,U,hU,rfl⟩ := h
  refine ⟨?_,_,(rename_continuous e).isOpen_preimage U hU,?_⟩
  · intro x hx
    have g := rename_sphere e (h hx)
    simpa [Function.comp_def] using g
  · ext x
    change radius (x ∘ e.symm) = 1 ∧ x ∘ e.symm ∈ U ↔ radius x = 1 ∧ x ∘ e.symm ∈ U
    rw [rename_radius]

theorem rename_cone [CharZero K] (h : asymptoticCone K X) :
    asymptoticCone K (renamed e X) := by
  refine ⟨rename_open e X h.1,?_⟩
  intro S hS hX
  obtain ⟨M,hm⟩ := h.2 _ (hS.image (rename_continuous e)) (Set.image_subset_iff.mpr hX)
  refine ⟨M,?_⟩
  intro n hn hM hS' d
  have u : realOrders (n ∘ e.symm) = realOrders n ∘ e.symm := rfl
  have r := hm (n ∘ e.symm) (fun i => hn _)
    (by rw [u,rename_radius]; exact hM)
    (by rw [u,rename_unit]; exact Set.mem_image_of_mem _ hS') d
  simpa [Function.comp_def] using rename_exact e _ r
end
end BiranII
