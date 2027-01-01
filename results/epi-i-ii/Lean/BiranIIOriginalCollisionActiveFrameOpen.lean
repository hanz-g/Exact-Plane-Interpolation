import BiranIIFrameRank
import Mathlib.Algebra.MvPolynomial.Rename

/-! One active collision step uses only a subset of the actual marked
centres. Pull its nonempty polynomial GL₂ condition to the *same*
original complete frame roster by the literal variable inclusion.
The witness extends by identity only at inactive centres. -/
namespace BiranII.OriginalCollisionActiveFrameOpen
set_option autoImplicit false
noncomputable section

theorem actual_general_frames_on_active_subset
    {k I : Type*} [Field k] [DecidableEq I] (A : Finset I)
    {P : (A → (k × k) ≃ₗ[k] (k × k)) → Prop}
    (hP : generalFrames P) :
    generalFrames (fun g : I → (k × k) ≃ₗ[k] (k × k) => P (fun i : A => g i.val)) := by
  classical
  obtain ⟨D,⟨h,hh⟩,hD⟩ := hP
  let j : ((A × Bool) × Bool) → ((I × Bool) × Bool) :=
    fun a => ((a.1.1.val,a.1.2),a.2)
  have hEval (g : I → (k × k) ≃ₗ[k] (k × k)) :
      MvPolynomial.eval (components (frameEntries g)) (MvPolynomial.rename j D) =
        MvPolynomial.eval (components (frameEntries (fun i : A => g i.val))) D := by
    rw [MvPolynomial.eval_rename]
    rfl
  let G (i : I) : (k × k) ≃ₗ[k] (k × k) :=
    if hi : i ∈ A then h ⟨i,hi⟩ else LinearEquiv.refl k (k × k)
  have hRes : (fun i : A => G i.val) = h := by
    funext i
    exact dite_eq_left i.property
  refine ⟨MvPolynomial.rename j D,⟨G,?_⟩,?_⟩
  · rw [hEval,hRes]
    exact hh
  · intro g hg
    exact hD _ (hEval g ▸ hg)

end
end BiranII.OriginalCollisionActiveFrameOpen
