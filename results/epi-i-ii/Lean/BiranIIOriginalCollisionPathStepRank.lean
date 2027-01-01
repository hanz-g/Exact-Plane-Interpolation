import BiranIIOriginalCollisionPathTrace
import BiranIIOriginalCollisionArbitraryFrameRows
import BiranIIOriginalBinarySimultaneousRestrictions

/-! The original multi-centre path's next rows are tested on the
actual common flag V(alpha), in the *separate* inner jet quotients.
The rank is the literal finite minimum in Proposition 5.3, attained
on a nonempty GL₂ open of the active centres. This is not the sum of
independent one-centre minimum ranks. -/
namespace BiranII.OriginalCollisionPathStepRank
open Module LinearMap OriginalCollisionPathTrace OriginalCollisionArbitraryFrameRows
open OriginalBinarySimultaneousRestrictions
open scoped BigOperators
set_option autoImplicit false
noncomputable section

variable {k V I : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [DecidableEq I]
  {Z : I → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module k (Z i)]

def originalCollisionStepRows [Infinite k]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (α : I → ℕ) (A : Finset I)
    (g : A → (k × k) ≃ₗ[k] (k × k)) :
    originalCollisionPathFlag F α →ₗ[k] (∀ i : A, Z i.val ⧸ previous (J i.val) (α i.val)) :=
  LinearMap.pi fun i => (layerTest (F i.val) (J i.val) (collisionBinaryFrame (g i))
    (α i.val)).domRestrict (originalCollisionPathFlag F α)

def originalCollisionStepValue
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (α : I → ℕ) (A : Finset I) (B : Finset A) : ℤ :=
  (finrank k (originalCollisionPathFlag F α) : ℤ) -
    (finrank k (originalCollisionPathFlag F
      (originalCollisionAdvance α (originalCollisionPathSubset A B))) : ℤ) +
      ∑ i ∈ Finset.univ \ B, (innerSize (J i.val) (α i.val) : ℤ)

def originalCollisionStepMinimum
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (α : I → ℕ) (A : Finset I) (m : ℕ) : Prop :=
  (∀ B : Finset A, (m : ℤ) ≤ originalCollisionStepValue F J α A B) ∧
    ∃ B : Finset A, originalCollisionStepValue F J α A B = m

omit [CharZero k] [FiniteDimensional k V] [DecidableEq I] in
theorem actual_original_collision_step_rows_kernel [Infinite k]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (α : I → ℕ) (A : Finset I)
    (g : A → (k × k) ≃ₗ[k] (k × k)) :
    ker (originalCollisionStepRows F J α A g) =
      accepted (originalCollisionPathTrace F α A)
        (originalBinaryFrameSubspace (fun i : A => symbolKernel (J i.val) (α i.val)) g)
        Finset.univ := by
  ext x
  rw [mem_ker,funext_iff,accepted,mem_common]
  simp only [Finset.mem_univ,true_implies]
  apply forall_congr'
  intro i
  change layerTest (F i.val) (J i.val) (collisionBinaryFrame (g i)) (α i.val) x.val = 0 ↔
    F i.val (α i.val) x.val ∈ (symbolKernel (J i.val) (α i.val)).map
      (binaryColumns (g i (0,1)) (g i (1,0)) (α i.val))
  rw [← collisionBinaryFrame_toLinearMap]
  exact layer_condition (F i.val) (J i.val) (collisionBinaryFrame (g i)) (α i.val) x.val

theorem actual_original_collision_step_rank [Infinite k]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (α : I → ℕ) (A : Finset I) :
    ∃ m : ℕ, originalCollisionStepMinimum F J α A m ∧
      generalFrames (fun g => finrank k (range (originalCollisionStepRows F J α A g)) = m) := by
  let r := originalCollisionPathTrace F α A
  let W (i : A) := symbolKernel (J i.val) (α i.val)
  obtain ⟨D,⟨g₀,hg₀⟩,hGood⟩ := actual_original_binary_simultaneous_restrictions r W
  have hMin (g : A → (k × k) ≃ₗ[k] (k × k))
      (hg : MvPolynomial.eval (components (frameEntries g)) D ≠ 0) :
      originalCollisionStepMinimum F J α A
        (finrank k (range (originalCollisionStepRows F J α A g))) := by
    have h := best_iff.mp (hGood g hg)
    have hK : ker (originalCollisionStepRows F J α A g) =
        accepted r (originalBinaryFrameSubspace W g) Finset.univ :=
      actual_original_collision_step_rows_kernel F J α A g
    have hDim : (finrank k (range (originalCollisionStepRows F J α A g)) : ℤ) +
        (finrank k (ker (originalCollisionStepRows F J α A g)) : ℤ) =
          finrank k (originalCollisionPathFlag F α) := by
      exact_mod_cast (originalCollisionStepRows F J α A g).finrank_range_add_finrank_ker
    have hR (B : Finset A) :
        originalCollisionStepValue F J α A B =
          (finrank k (originalCollisionPathFlag F α) : ℤ) -
            corner (outerCount r) (fun i => (codim (W i) : ℤ)) B := by
      have hH : outerCount r B = (finrank k (originalCollisionPathFlag F
          (originalCollisionAdvance α (originalCollisionPathSubset A B))) : ℤ) :=
        actual_original_collision_path_trace_dimensions F α A B
      unfold originalCollisionStepValue corner
      rw [hH]
      simp only [innerSize, W]
      ring
    unfold originalCollisionStepMinimum
    constructor
    · intro B
      have hb := h.1 B
      rw [← hK] at hb
      rw [hR]
      omega
    · obtain ⟨B,hb⟩ := h.2
      rw [← hK] at hb
      refine ⟨B,?_⟩
      rw [hR]
      omega
  let m := finrank k (range (originalCollisionStepRows F J α A g₀))
  have hm : originalCollisionStepMinimum F J α A m := hMin g₀ hg₀
  refine ⟨m,hm,D,⟨g₀,hg₀⟩,?_⟩
  intro g hg
  have h := hMin g hg
  obtain ⟨B,hB⟩ := hm.2
  obtain ⟨C,hC⟩ := h.2
  have h1 := h.1 B
  have h2 := hm.1 C
  omega

end
end BiranII.OriginalCollisionPathStepRank
