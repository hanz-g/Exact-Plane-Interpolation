import BiranIIBlocks

/-! Corollary 3.2, the varying-cost symmetry improvement. The outer
dimensions are the common kernels of the SAME restriction arrows,
not separate independent ranks. All costs here are nonnegative,
as are the native attaching-image codimensions. The maximum has a
representative decreasing by cost inside each block, with no split
tie, and no selected zero codimension. -/
namespace BiranII
open Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v w z
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {τ : Type w} [DecidableEq τ]
variable {k : Type u} [Field k] {V : Type z} [AddCommGroup V] [Module k V]
variable [FiniteDimensional k V]
variable {S : ι → Type z} [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)]

theorem actual_corner_ordered_blocks_no_split_tie
    (r : ∀ i, V →ₗ[k] S i) (block : ι → τ) (c : ι → ℤ)
    (hc : ∀ i, 0 ≤ c i)
    (hh : ∀ A B, blockCount block A = blockCount block B → outerCount r A = outerCount r B)
    (u : ℤ) (h : maximumAt (corner (outerCount r) c) u) :
    ∃ J : Finset ι, corner (outerCount r) c J = u ∧
      (∀ i ∈ J, c i ≠ 0) ∧
      (∀ i ∈ J, ∀ j, block i = block j → c i ≤ c j → j ∈ J) := by
  classical
  obtain ⟨J,e,g⟩ := greatest_max (corner_supermod (outer_supermod r) c) h
  have hOrder : ∀ i ∈ J, ∀ j, block i = block j → c i ≤ c j → j ∈ J := by
    intro i hi j hij hcij
    by_contra hj
    let σ := Equiv.swap i j
    have b (x : ι) : block (σ x) = block x := by
      unfold σ
      by_cases h₁ : x = i
      · rw [h₁, Equiv.swap_apply_left, hij]
      by_cases h₂ : x = j
      · rw [h₂, Equiv.swap_apply_right, hij]
      · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    have hRest : (∑ x ∈ J.erase i, c (σ.toEmbedding x)) =
        ∑ x ∈ J.erase i, c x := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
      have hxj : x ≠ j := by
        intro hEq
        subst x
        exact hj (Finset.mem_erase.mp hx).2
      change c (σ x) = c x
      dsimp only [σ]
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    have ha := Finset.sum_erase_add J (fun x => c (σ.toEmbedding x)) hi
    have hb := Finset.sum_erase_add J c hi
    have hσi : c (σ.toEmbedding i) = c j :=
      congrArg c (Equiv.swap_apply_left i j)
    rw [hRest,hσi] at ha
    have hV : corner (outerCount r) c (J.map σ.toEmbedding) = u + c j - c i := by
      rw [corner_formula, hh _ _ (relabel_count block σ b J), Finset.sum_map]
      have hE := e
      rw [corner_formula] at hE
      omega
    have hLe := h.1 (J.map σ.toEmbedding)
    have hEq : corner (outerCount r) c (J.map σ.toEmbedding) = u := by omega
    exact hj (g _ hEq (Finset.mem_map.mpr ⟨i,hi,Equiv.swap_apply_left i j⟩))
  let J' := J.filter (fun i => c i ≠ 0)
  have hInc : J' ⊆ J := Finset.filter_subset _ _
  have hincl : zerosOn r J ≤ zerosOn r J' := by
    intro x hx
    simp only [zerosOn, mem_common] at hx ⊢
    exact fun i hi => hx i (hInc hi)
  have hAnti : outerCount r J ≤ outerCount r J' := by
    unfold outerCount
    exact_mod_cast Submodule.finrank_mono hincl
  have hSum : (∑ i ∈ J', c i) = ∑ i ∈ J, c i :=
    Finset.sum_filter_ne_zero J
  have hJ' : corner (outerCount r) c J' = u := by
    have hb := h.1 J'
    rw [corner_formula,hSum] at hb
    rw [corner_formula,hSum]
    rw [corner_formula] at e
    omega
  refine ⟨J',hJ',?_,?_⟩
  · exact fun i hi => (Finset.mem_filter.mp hi).2
  · intro i hi j hij hcij
    have hi' := Finset.mem_filter.mp hi
    have hj : j ∈ J := hOrder i hi'.1 j hij hcij
    have hcj : c j ≠ 0 := by
      have hci := hc i
      have hn := hi'.2
      omega
    exact Finset.mem_filter.mpr ⟨hj,hcj⟩
end
end BiranII
