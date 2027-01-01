import BiranIIOriginalCollisionPathStepRank
import BiranIIMulti

/-! The lost rank in a simultaneous step is bounded by the dimension
of its actual allowed initial forms. This is the first term in the
printed comparison of the full path bound with B(k), not a comparison
only of the final evaluated ranks. -/
namespace BiranII.OriginalCollisionPathLossBeforeTwist
open Module LinearMap OriginalCollisionPathTrace OriginalCollisionArbitraryFrameRows
open OriginalCollisionPathStepRank OriginalBinarySimultaneousRestrictions
open scoped BigOperators
set_option autoImplicit false
noncomputable section

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [DecidableEq I] [Infinite k]
  {Z : I → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module k (Z i)]

theorem actual_original_collision_step_allowed_forms_bound
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (α : I → ℕ) (A : Finset I) (g : A → (k × k) ≃ₗ[k] (k × k)) :
    (finrank k (originalCollisionPathFlag F α) : ℤ) -
      finrank k (originalCollisionPathFlag F (originalCollisionAdvance α A)) -
      finrank k (range (originalCollisionStepRows F J α A g)) ≤
        (∑ i : A, finrank k (symbolKernel (J i.val) (α i.val)) : ℕ) := by
  classical
  let r := originalCollisionPathTrace F α A
  let W := originalBinaryFrameSubspace (fun i : A => symbolKernel (J i.val) (α i.val)) g
  let s (i : A) := (W i).subtype
  let R := LinearMap.pi r
  have hW : (fun i => range (s i)) = W := funext fun i => (W i).range_subtype
  have hP := pullback_dim R ⊤ (range (piMap s))
  rw [top_inf_eq,Submodule.map_top,top_inf_eq] at hP
  have hAccepted : accepted r W Finset.univ = (range (piMap s)).comap R := by
    calc
      accepted r W Finset.univ = accepted r (fun i => range (s i)) Finset.univ :=
        congrArg (fun W' => accepted r W' Finset.univ) hW.symm
      _ = (range (piMap s)).comap R := accepted_as_comap r s
  rw [← hAccepted] at hP
  have hK : ker (originalCollisionStepRows F J α A g) = accepted r W Finset.univ :=
    actual_original_collision_step_rows_kernel F J α A g
  have hRaw : ker R = zerosOn r Finset.univ := by
    ext x
    rw [mem_ker,zerosOn,mem_common]
    constructor
    · intro h i _
      exact mem_ker.mpr (congrFun h i)
    · intro h
      funext i
      exact mem_ker.mp (h i (Finset.mem_univ i))
  have hFull : originalCollisionPathSubset A Finset.univ = A := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact j.property
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
  have hTrace := actual_original_collision_path_trace_dimensions F α A Finset.univ
  rw [hFull] at hTrace
  have hD : finrank k (ker R) =
      finrank k (originalCollisionPathFlag F (originalCollisionAdvance α A)) := by
    rw [hRaw]
    change (finrank k (zerosOn r Finset.univ) : ℤ) =
      (finrank k (originalCollisionPathFlag F (originalCollisionAdvance α A)) : ℤ) at hTrace
    exact_mod_cast hTrace
  have hB : finrank k (range R ⊓ range (piMap s) : Submodule k _) ≤
      finrank k (range (piMap s)) := Submodule.finrank_mono inf_le_right
  have hS := (piMap s).finrank_range_add_finrank_ker
  rw [finrank_pi_fintype] at hS
  have hDim (i : A) : finrank k (W i) = finrank k (symbolKernel (J i.val) (α i.val)) :=
    LinearEquiv.finrank_map_eq (collisionBinaryFrame (g i) (α i.val))
      (symbolKernel (J i.val) (α i.val))
  rw [show (∑ i : A, finrank k (W i)) =
      ∑ i : A, finrank k (symbolKernel (J i.val) (α i.val)) from
        Finset.sum_congr rfl fun i _ => hDim i] at hS
  rw [← hK,hD] at hP
  have hRank := (originalCollisionStepRows F J α A g).finrank_range_add_finrank_ker
  omega

theorem actual_original_collision_step_minimum_loss [CharZero k]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (α : I → ℕ) (A : Finset I) (m : ℕ)
    (hm : originalCollisionStepMinimum F J α A m) :
    (finrank k (originalCollisionPathFlag F α) : ℤ) -
      finrank k (originalCollisionPathFlag F (originalCollisionAdvance α A)) - m ≤
        (∑ i : A, (α i.val+1 - innerSize (J i.val) (α i.val)) : ℕ) := by
  obtain ⟨r,hr,D,⟨g,hg⟩,hOpen⟩ := actual_original_collision_step_rank F J α A
  obtain ⟨B,hB⟩ := hm.2
  obtain ⟨C,hC⟩ := hr.2
  have h1 := hm.1 C
  have h2 := hr.1 B
  have hEq : r = m := by omega
  have hRank := hOpen g hg
  have h := actual_original_collision_step_allowed_forms_bound F J α A g
  rw [hRank,hEq] at h
  have hS (i : A) : finrank k (symbolKernel (J i.val) (α i.val)) =
      α i.val+1 - innerSize (J i.val) (α i.val) := by
    have hLe := (symbolKernel (J i.val) (α i.val)).finrank_le
    have hDim : finrank k (Layer k (α i.val)) = α i.val+1 := by simp [Layer]
    unfold innerSize codim
    rw [hDim] at hLe ⊢
    omega
  rw [show (∑ i : A, finrank k (symbolKernel (J i.val) (α i.val))) =
      ∑ i : A, (α i.val+1 - innerSize (J i.val) (α i.val)) from
        Finset.sum_congr rfl fun i _ => hS i] at h
  exact h

end
end BiranII.OriginalCollisionPathLossBeforeTwist
