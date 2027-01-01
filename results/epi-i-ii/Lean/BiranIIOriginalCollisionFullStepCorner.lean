import BiranIIOriginalCollisionPathStepRank
import Mathlib.Data.Finset.BooleanAlgebra

/-! At the original prescribed tuple alpha=k, the active set is the
whole original centre roster. Its finite minimum is the complement
of the *literal* maximum over every subset of original centres,
not a maximum over a different label set. -/
namespace BiranII.OriginalCollisionFullStepCorner
open Module OriginalCollisionPathTrace OriginalCollisionPathStepRank
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem actual_original_collision_full_step_maximum
    {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Fintype I] [DecidableEq I]
    {Z : I → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module k (Z i)]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (α : I → ℕ) (m : ℕ)
    (hm : originalCollisionStepMinimum F J α (Finset.univ : Finset I) m) :
    maximumAt (fun B : Finset I =>
      (finrank k (originalCollisionPathFlag F (originalCollisionAdvance α B)) : ℤ) -
        ∑ i ∈ Finset.univ \ B, (innerSize (J i) (α i) : ℤ))
      ((finrank k (originalCollisionPathFlag F α) : ℤ) - m) := by
  classical
  let U : Finset I := Finset.univ
  let e : U ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  let f : I ↪ U := ⟨fun i => ⟨i,Finset.mem_univ i⟩,
    fun _ _ h => congrArg Subtype.val h⟩
  have hE : (Finset.univ : Finset U).map e = (Finset.univ : Finset I) :=
    Finset.map_univ_of_surjective (fun i => ⟨f i,rfl⟩)
  have hMap (B : Finset I) : (B.map f).map e = B := by
    rw [Finset.map_map]
    have h : f.trans e = Function.Embedding.refl I := by ext i; rfl
    rw [h,Finset.map_refl]
  let H (B : Finset I) : ℤ :=
    (finrank k (originalCollisionPathFlag F (originalCollisionAdvance α B)) : ℤ) -
      ∑ i ∈ Finset.univ \ B, (innerSize (J i) (α i) : ℤ)
  have hValue (B : Finset U) :
      originalCollisionStepValue F J α U B =
        (finrank k (originalCollisionPathFlag F α) : ℤ) - H (B.map e) := by
    have hS : (∑ i ∈ (Finset.univ : Finset U) \ B, (innerSize (J i.val) (α i.val) : ℤ)) =
        ∑ i ∈ (Finset.univ : Finset I) \ B.map e, (innerSize (J i) (α i) : ℤ) := by
      rw [← hE,← Finset.map_sdiff,Finset.sum_map]
      exact Finset.sum_congr rfl (fun i _ => rfl)
    unfold originalCollisionStepValue H
    have he : originalCollisionPathSubset U B = B.map e := rfl
    rw [he,hS]
    ring
  change maximumAt H ((finrank k (originalCollisionPathFlag F α) : ℤ)-m)
  constructor
  · intro B
    have h := hm.1 (B.map f)
    change (m : ℤ) ≤ originalCollisionStepValue F J α U (B.map f) at h
    rw [hValue,hMap] at h
    omega
  · obtain ⟨B,hB⟩ := hm.2
    refine ⟨B.map e,?_⟩
    have h : originalCollisionStepValue F J α U B = m := hB
    rw [hValue] at h
    omega

end
end BiranII.OriginalCollisionFullStepCorner
