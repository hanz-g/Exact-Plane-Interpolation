import BiranIIBinaryExceptionalSet
import BiranIIPointwiseReplacement
import BiranIIDefects

/-! Lemmas 2.4 and 2.5, finite parameter version. The families can be
arbitrary collections. Single-space attainment suffices. -/
namespace BiranII.BinaryTest
open Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

variable [CharZero K] {d : ι → ℕ}

theorem pointwise (r : ∀ i, V →ₗ[K] (Fin (d i) → K))
    (D : ∀ i, Set (Submodule K (Fin (d i) → K))) (c : ι → ℕ)
    (h : ∀ i, ∀ X : Submodule K (Fin (d i) → K),
      ∃ T ∈ D i, codim T = c i ∧ transverse X T) :
    ∃ L : ∀ i, Submodule K (Fin (d i) → K), (∀ i, L i ∈ D i ∧ codim (L i) = c i) ∧
      bestCorner (outerCount r) (fun i => (c i : ℤ)) Finset.univ ∅
        (finrank K (accepted r L Finset.univ) : ℤ) := by
  have all (i : ι) :
      selects (fun j => (Set.univ : Set (Submodule K (Fin (d j) → K)))) c i := by
    intro T
    obtain ⟨E,_,ec,_⟩ := h i ⊥
    obtain ⟨B,_,f⟩ := finite_family (d := fun _ : Finset ι => d i) T (fun _ => E)
    let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset B
    refine ⟨E.map (twist (d i) t).toLinearMap, Set.mem_univ _, ?_, f t ht⟩
    unfold codim at ec ⊢
    rwa [LinearEquiv.finrank_map_eq]
  obtain ⟨W,hw,opt⟩ := independent_restrictions r _ c all
  exact pointwise_from_optimal r D c h W (fun i => (hw i).2) opt

theorem finite_grid (r : ∀ i, V →ₗ[K] (Fin (d i) → K))
    (W : ∀ i, Submodule K (Fin (d i) → K)) (S : ι → Finset K)
    (h : ∀ i, 2 * cost (W i) < (S i).card) :
    ∃ t : ι → K, (∀ i, t i ∈ S i) ∧
      bestCorner (outerCount r) (fun i => (codim (W i) : ℤ)) Finset.univ ∅
        (finrank K (accepted r (fun i => (W i).map (twist (d i) (t i)).toLinearMap)
          Finset.univ) : ℤ) := by
  let D : ∀ i, Set (Submodule K (Fin (d i) → K)) :=
    fun i => {L | ∃ t ∈ S i, (W i).map (twist (d i) t).toLinearMap = L}
  have one (i) (X : Submodule K (Fin (d i) → K)) :
      ∃ T ∈ D i, codim T = codim (W i) ∧ transverse X T := by
    obtain ⟨t,ht,f⟩ := select X (W i) (S i)
      ((Nat.mul_le_mul_left 2 (min_le_right _ _)).trans_lt (h i))
    refine ⟨_,⟨t,ht,rfl⟩,?_,f⟩
    unfold codim
    rw [LinearEquiv.finrank_map_eq]
  obtain ⟨L,hl,opt⟩ := pointwise r D (fun i => codim (W i)) one
  have rep (i) : ∃ t ∈ S i, (W i).map (twist (d i) t).toLinearMap = L i := (hl i).1
  choose t ht et using rep
  refine ⟨t,ht,?_⟩
  rw [show (fun i => (W i).map (twist (d i) (t i)).toLinearMap) = L from funext et]
  exact opt

end
end BiranII.BinaryTest
