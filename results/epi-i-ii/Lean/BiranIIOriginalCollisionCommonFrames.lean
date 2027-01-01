import BiranIIFrameRank
import BiranIIGeneral

/-! The finite intersection required by the original multi-centre
collision path is inside the same product of actual GL₂ frame changes.
Join any two good tuples by the actual affine line of their columns;
the line of endomorphisms is invertible cofinitely by the existing
polynomial rank lemma at zero. No independently chosen frame per
degree or step is retained. -/
namespace BiranII.OriginalCollisionCommonFrames
open Module LinearMap Filter
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem actual_general_frames_and
    {k I : Type*} [Field k] [Infinite k] [Finite I]
    {P Q : (I → (k × k) ≃ₗ[k] (k × k)) → Prop}
    (hP : generalFrames P) (hQ : generalFrames Q) :
    generalFrames (fun g => P g ∧ Q g) := by
  classical
  obtain ⟨A,⟨g,hg⟩,hA⟩ := hP
  obtain ⟨B,⟨h,hh⟩,hB⟩ := hQ
  let r := frameEntries g
  let s := frameEntries h
  let L (t : k) (i : I) : (k × k) →ₗ[k] (k × k) :=
    (g i).toLinearMap + t • ((h i).toLinearMap - (g i).toLinearMap)
  have hPath (i : I) (z : k × k) : polyPath (fun t => L t i z) := by
    change polyPath (fun t : k => g i z + t • (((h i).toLinearMap - (g i).toLinearMap) z))
    simpa only [pow_one] using path_add (path_const (K := k) (g i z))
      (path_scale (path_const (K := k) (((h i).toLinearMap - (g i).toLinearMap) z)) 1)
  have hZero (i : I) : L 0 i = (g i).toLinearMap := by
    simp [L]
  have hInjective (i : I) : ∀ᶠ t : k in cofinite, Function.Injective (L t i) := by
    refine (generic_ker_bound (fun t => L t i) (hPath i)).mono ?_
    intro t ht
    rw [hZero i,LinearMap.ker_eq_bot.mpr (g i).injective,finrank_bot] at ht
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ht))
  have hAll : ∀ᶠ t : k in cofinite, ∀ i, Function.Injective (L t i) :=
    eventually_all.mpr hInjective
  have hFirst := join_good A r s 0 (by rw [join_zero]; exact hg)
  have hSecond := join_good B r s 1 (by rw [join_one]; exact hh)
  obtain ⟨t,⟨htA,htB⟩,htL⟩ := ((hFirst.and hSecond).and hAll).exists
  let f (i : I) : (k × k) ≃ₗ[k] (k × k) :=
    LinearEquiv.ofBijective (L t i) ⟨htL i,LinearMap.surjective_of_injective (htL i)⟩
  have hFrame : frameEntries f = joinConfig r s t := by
    funext z
    rcases z with ⟨i,b⟩
    cases b <;> rfl
  refine ⟨A*B,⟨f,?_⟩,?_⟩
  · rw [map_mul,hFrame]
    exact mul_ne_zero htA htB
  · intro f' hf'
    rw [map_mul] at hf'
    exact ⟨hA f' (left_ne_zero_of_mul hf'),hB f' (right_ne_zero_of_mul hf')⟩

theorem actual_general_frames_finite_common
    {k I S : Type*} [Field k] [Infinite k] [Finite I] [Fintype S]
    (P : S → (I → (k × k) ≃ₗ[k] (k × k)) → Prop)
    (hP : ∀ j, generalFrames (P j)) :
    generalFrames (fun g => ∀ j, P j g) := by
  classical
  have h (J : Finset S) : generalFrames (fun g => ∀ j ∈ J, P j g) := by
    induction J using Finset.induction_on with
    | empty =>
        refine ⟨1,⟨fun _ => LinearEquiv.refl k (k × k),?_⟩,?_⟩
        · rw [map_one]
          exact one_ne_zero
        · intro g _ j hj
          exact False.elim (Finset.notMem_empty j hj)
    | @insert j J hj ih =>
        obtain ⟨D,hD,hOpen⟩ := actual_general_frames_and (hP j) ih
        refine ⟨D,hD,?_⟩
        intro g hg i hi
        have hp := hOpen g hg
        rcases Finset.mem_insert.mp hi with h|h
        · subst i
          exact hp.1
        · exact hp.2 i h
  obtain ⟨D,hD,hOpen⟩ := h Finset.univ
  exact ⟨D,hD,fun g hg i => hOpen g hg i (Finset.mem_univ i)⟩

end
end BiranII.OriginalCollisionCommonFrames
