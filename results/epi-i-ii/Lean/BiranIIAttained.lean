import BiranIIOuterTrace

/-! The same integer attaining the defect maximum bounds actual
fat point sections and counts the space of matching traces. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]

theorem bubble_formula (n : ι → ℕ) (p : ι → K × K) (k : ℕ) :
    (finrank K (bubbleSpace n p k) : ℤ) =
      (tri (k+1) : ℤ) - jetLength n + bubbleExcess n p k := by
  rw [← (bubble_isom n p k).finrank_eq,bubbleExcess]
  have h := previous_size n p (k+1)
  have e := (previous (layerAt n p) (k+1)).finrank_le
  rw [target_dimension] at e
  unfold planeDim at h
  omega

variable {A V U : Type*} [CharZero K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq ι]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A) (T : Frame K A) (u : ι → U)
  (k : ι → ℕ) {J : ι → Type*} [∀ i, Fintype (J i)]
  (n : ∀ i, J i → ℕ) (p : ∀ i, J i → K × K)

theorem actual_seams (ht : ∀ z, cotangentSpan T (ev z)) :
    ∃ q : ∀ i, bubbleSpace (n i) (p i) (k i) →ₗ[K] Layer K (k i),
      (∀ i, q i ∈ motionFamily (fun j => bubbleTrace (n j) (p j) (k j)) i) ∧
      maximumAt (defectValue ev C u k n p)
        (finrank K (multiSeam (outerTrace ev C T u k) q)) := by
  obtain ⟨q,hq,h⟩ := binary_gluing (d := fun i => k i+1)
    (outerTrace ev C T u k) (fun i => bubbleTrace (n i) (p i) (k i)) k
    (fun i => jetLength (n i)) (fun i => bubbleExcess (n i) (p i) (k i))
    (fun _ => rfl) (fun _ => bubble_formula _ _ _)
  have b : (fun i => (finrank K (ker (bubbleTrace (n i) (p i) (k i))) : ℤ)) =
      (fun i => (planeDim (n i) (p i) (k i) : ℤ)) := funext fun i =>
    congrArg Nat.cast (trace_isom (n i) (p i) (k i)).finrank_eq
  rw [traced_faces ev C T u k ht,b] at h
  exact ⟨q,hq,h⟩

end
end BiranII
