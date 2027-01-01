import BiranIIFrameRank

/-! The generic trace formula on a nonempty principal open subset of
    GL₂(K)^I in its actual matrix entries, not the larger product GL(S_i). -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : ι → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
  [∀ i, FiniteDimensional K (B i)] {d : ι → ℕ}
  (r : ∀ i, V →ₗ[K] Layer K (d i)) (s : ∀ i, B i →ₗ[K] Layer K (d i))

theorem every_frame [Infinite K] (T γ : ι → ℕ)
    (hw : ∀ i, (finrank K (B i) : ℤ) = (tri (d i + 1) : ℤ) - T i + γ i)
    (g : ι → (K × K) ≃ₗ[K] (K × K)) (J : Finset ι) :
    defects (outerCount r) (fun i => (T i : ℤ) - tri (d i))
      (fun i => (finrank K (ker (s i)) : ℤ)) (fun i => (γ i : ℤ)) J ≤
        (finrank K (multiSeam r (columnTrace s (frameEntries g))) : ℤ) := by
  let q := columnTrace s (frameEntries g)
  have e : (fun i => (finrank K (ker (s i)) : ℤ)) = fun i => (finrank K (ker (q i)) : ℤ) :=
    funext fun i => by dsimp only [q]; rw [frame_ker]
  have b := bubble_codim q d T γ (fun i => by simp [Layer]) hw
  rw [e,defect_formula (outerCount r) b J,corner,← add_sub_assoc]
  exact central_lower r q J

theorem general_frame_formula [CharZero K] (T γ : ι → ℕ)
    (hw : ∀ i, (finrank K (B i) : ℤ) = (tri (d i + 1) : ℤ) - T i + γ i) :
    generalFrames (fun g => maximumAt (defects (outerCount r)
      (fun i => (T i : ℤ) - tri (d i)) (fun i => (finrank K (ker (s i)) : ℤ))
      (fun i => (γ i : ℤ))) (finrank K (multiSeam r (columnTrace s (frameEntries g))))) := by
  obtain ⟨q,hq,h⟩ := binary_gluing (d := fun i => d i + 1) r s d T γ (fun _ => rfl) hw
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨P,hP,hf⟩ := general_upper r s q hq
  refine ⟨P,hP,fun g hg => ⟨every_frame r s T γ hw g,?_⟩⟩
  obtain ⟨J,hJ⟩ := h.2
  refine ⟨J,le_antisymm (every_frame r s T γ hw g J) ?_⟩
  rw [hJ]
  exact Int.ofNat_le.mpr (hf g hg)

end
end BiranII
