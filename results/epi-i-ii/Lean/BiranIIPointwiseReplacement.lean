import BiranIICorners

/-! A replacement argument for II, Lemma 2.5. Existing optimality is
preserved one coordinate at a time. A single test per coordinate suffices,
even when no one member of a family passes a list of tests. -/
namespace BiranII.BinaryTest
open Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

variable {S : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
  [∀ i, FiniteDimensional K (S i)]

theorem change_one (r : ∀ i, V →ₗ[K] S i) (W : ∀ i, Submodule K (S i))
    (i : ι) (T : Submodule K (S i)) (c : codim T = codim (W i))
    (h : transverse ((accepted r W (Finset.univ.erase i)).map (r i)) T) :
    finrank K (accepted r (Function.update W i T) Finset.univ) ≤
      finrank K (accepted r W Finset.univ) := by
  let I := Finset.univ.erase i
  have hi : i ∉ I := Finset.notMem_erase i _
  have e (L : ∀ i, Submodule K (S i)) :
      accepted r L Finset.univ = accepted r L I ⊓ (L i).comap (r i) := by
    have f := common_insert (fun j => (L j).comap (r j)) I i
    rw [show insert i I = Finset.univ from Finset.insert_erase (Finset.mem_univ _)] at f
    exact f
  rw [e (Function.update W i T),e W,update_preserves r W hi T,
    Function.update_self,(step_iff (r i) (accepted r W I) T).2.mpr h,c]
  exact (step_iff (r i) (accepted r W I) (W i)).1

theorem replace_all (r : ∀ i, V →ₗ[K] S i) (W : ∀ i, Submodule K (S i))
    (D : ∀ i, Set (Submodule K (S i)))
    (h : ∀ i, ∀ X : Submodule K (S i), ∃ T ∈ D i, codim T = codim (W i) ∧ transverse X T)
    (I : Finset ι) :
    ∃ L : ∀ i, Submodule K (S i),
      (∀ i ∈ I, L i ∈ D i) ∧ (∀ i, codim (L i) = codim (W i)) ∧
        finrank K (accepted r L Finset.univ) ≤ finrank K (accepted r W Finset.univ) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨W,by simp,fun _ => rfl,le_rfl⟩
  | @insert i I hi ih =>
    obtain ⟨L,mem,c,le⟩ := ih
    obtain ⟨T,ht,ct,tr⟩ := h i ((accepted r L (Finset.univ.erase i)).map (r i))
    refine ⟨Function.update L i T, ?_, ?_, (change_one r L i T (ct.trans (c i).symm) tr).trans le⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa using ht
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact mem j hj
    · intro j
      by_cases e : j = i
      · subst j
        simpa using ct
      · rw [Function.update_of_ne e,c]

theorem pointwise_from_optimal (r : ∀ i, V →ₗ[K] S i)
    (D : ∀ i, Set (Submodule K (S i))) (c : ι → ℕ)
    (h : ∀ i, ∀ X : Submodule K (S i), ∃ T ∈ D i, codim T = c i ∧ transverse X T)
    (W : ∀ i, Submodule K (S i)) (cw : ∀ i, codim (W i) = c i)
    (opt : bestCorner (outerCount r) (fun i => (c i : ℤ)) Finset.univ ∅
        (finrank K (accepted r W Finset.univ) : ℤ)) :
    ∃ L : ∀ i, Submodule K (S i), (∀ i, L i ∈ D i ∧ codim (L i) = c i) ∧
      bestCorner (outerCount r) (fun i => (c i : ℤ)) Finset.univ ∅
        (finrank K (accepted r L Finset.univ) : ℤ) := by
  obtain ⟨L,mem,cl,le⟩ := replace_all r W D (fun i => by rw [cw]; exact h i) Finset.univ
  have ec (i) := (cl i).trans (cw i)
  refine ⟨L,fun i => ⟨mem i (Finset.mem_univ _),ec i⟩,?_⟩
  obtain ⟨A,ha,eq⟩ := opt.2
  have low := every_position r L Finset.univ ∅ A ha
  unfold restrictedCount zerosOn at low
  rw [common_empty,inf_top_eq] at low
  simp only [ec] at low
  rw [eq] at low
  rw [show finrank K (accepted r L Finset.univ) = finrank K (accepted r W Finset.univ) from le.antisymm (Int.ofNat_le.mp low)]
  exact opt

end
end BiranII.BinaryTest
