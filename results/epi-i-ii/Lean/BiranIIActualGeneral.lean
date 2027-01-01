import BiranIIFrameFormula
import BiranIIAttained
import BiranIIDefectBound

/-! The same defect maximum controls ordered fat points and computes
    the matching dimension on a nonempty open set of actual frames. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A V U ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι] [DecidableEq ι]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A) (T : Frame K A) (u : ι → U)
  (k : ι → ℕ) {J : ι → Type*} [∀ i, Fintype (J i)]
  (n : ∀ i, J i → ℕ) (p : ∀ i, J i → K × K)

def centreCount (g : ι → (K × K) ≃ₗ[K] (K × K)) : ℤ :=
  finrank K (multiSeam (outerTrace ev C T u k)
    (columnTrace (fun i => bubbleTrace (n i) (p i) (k i)) (frameEntries g)))

theorem actual_general (ht : ∀ z, cotangentSpan T (ev z)) :
    generalFrames (fun g => maximumAt (defectValue ev C u k n p) (centreCount ev C T u k n p g)) := by
  have h := general_frame_formula (outerTrace ev C T u k)
    (fun i => bubbleTrace (n i) (p i) (k i))
    (fun i => jetLength (n i)) (fun i => bubbleExcess (n i) (p i) (k i))
    (fun i => bubble_formula _ _ _)
  have b : (fun i => (finrank K (ker (bubbleTrace (n i) (p i) (k i))) : ℤ)) =
      (fun i => (planeDim (n i) (p i) (k i) : ℤ)) := funext fun i =>
    congrArg Nat.cast (trace_isom (n i) (p i) (k i)).finrank_eq
  rw [traced_faces ev C T u k ht,b] at h
  exact h

end
end BiranII
