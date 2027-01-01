import BiranIIOriginalCollisionPathStepRank
import BiranIIOriginalCollisionCommonFrames
import BiranIIOriginalCollisionActiveFrameOpen

/-! All the literal finite minima of an arbitrary finite path are
realized by one GL₂ frame per original centre. The active subtype
may change at each step; the original frame tuple never changes. -/
namespace BiranII.OriginalCollisionPathCommonRank
open Module LinearMap OriginalCollisionPathStepRank OriginalCollisionCommonFrames
open OriginalCollisionActiveFrameOpen
set_option autoImplicit false
noncomputable section

theorem actual_original_collision_path_same_frame_minima
    {k V I : Type*} [Field k] [CharZero k] [Infinite k] [Finite I] [DecidableEq I]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {Z : I → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module k (Z i)]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (α : ℕ → I → ℕ) (A : ℕ → Finset I) (N : ℕ) :
    ∃ r : ℕ → ℕ, (∀ t, originalCollisionStepMinimum F J (α t) (A t) (r t)) ∧
      generalFrames (fun g : I → (k × k) ≃ₗ[k] (k × k) =>
        ∀ t < N, finrank k (range (originalCollisionStepRows F J (α t) (A t)
          (fun i : A t => g i.val))) = r t) := by
  classical
  choose r hr hOpen using fun t : ℕ => actual_original_collision_step_rank F J (α t) (A t)
  let P (t : Fin N) (g : I → (k × k) ≃ₗ[k] (k × k)) :=
    finrank k (range (originalCollisionStepRows F J (α t.val) (A t.val)
      (fun i : A t.val => g i.val))) = r t.val
  have hP (t : Fin N) : generalFrames (P t) :=
    actual_general_frames_on_active_subset (A t.val) (hOpen t.val)
  obtain ⟨D,hD,hCommon⟩ := actual_general_frames_finite_common P hP
  refine ⟨r,hr,D,hD,?_⟩
  intro g hg t ht
  exact hCommon g hg ⟨t,ht⟩

end
end BiranII.OriginalCollisionPathCommonRank
