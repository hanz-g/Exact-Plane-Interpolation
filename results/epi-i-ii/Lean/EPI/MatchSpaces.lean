import EPI.MatchAllocate

/-! Rank of a sum of subspaces is a normalized, monotone submodular
function. The two ambient vector spaces may be different. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (U : I → Submodule K V) (T : I → Submodule K W)

def whole (U : I → Submodule K V) (X : Finset I) := ⨆ i : X, U i.val

def size (U : I → Submodule K V) (X : Finset I) := finrank K (whole U X)

omit [DecidableEq I] in
theorem whole_le {X Y : Finset I} (l : X ⊆ Y) : whole U X ≤ whole U Y := by
  refine iSup_le fun i => ?_
  exact le_iSup_of_le (⟨i.val,l i.property⟩ : Y) le_rfl

theorem whole_union (X Y : Finset I) :
    whole U (X ∪ Y) = whole U X ⊔ whole U Y := by
  refine le_antisymm ?_ (sup_le (whole_le U subset_union_left) (whole_le U subset_union_right))
  refine iSup_le fun i => ?_
  rcases mem_union.mp i.property with h|h
  · exact le_sup_of_le_left (le_iSup_of_le (⟨i.val,h⟩ : X) le_rfl)
  exact le_sup_of_le_right (le_iSup_of_le (⟨i.val,h⟩ : Y) le_rfl)

omit [DecidableEq I] in
theorem whole_empty : whole U ∅ = ⊥ := by
  exact eq_bot_iff.mpr (iSup_le fun i => False.elim (notMem_empty _ i.property))

omit [DecidableEq I] in
theorem size_zero : size U ∅ = 0 := by rw [size,whole_empty U,finrank_bot]

variable [FiniteDimensional K V] [FiniteDimensional K W]

omit [DecidableEq I] in
theorem size_mono : Monotone (size U) :=
  fun _ _ l => Submodule.finrank_mono (whole_le U l)

theorem size_submod : Submod (size U) := by
  intro X Y
  have h : whole U (X ∩ Y) ≤ whole U X ⊓ whole U Y :=
    le_inf (whole_le U inter_subset_left) (whole_le U inter_subset_right)
  have b := Submodule.finrank_mono h
  have e := Submodule.finrank_sup_add_finrank_inf_eq (whole U X) (whole U Y)
  unfold size
  rw [whole_union]
  omega

theorem space_counts [Fintype I] {c : I → ℕ} {a : ℕ} :
    (∃ x : I → ℕ, x ≤ c ∧ ∑ i, x i = a ∧
        (∀ X : Finset I, ∑ i ∈ X, x i ≤ size U X) ∧
        (∀ Y : Finset I, ∑ i ∈ Y, x i ≤ size T Y)) ↔
      ∀ X Y, Disjoint X Y → a ≤ size U X + size T Y + spare c X Y := by
  have e := counts (a:=a) (c:=c) (size_submod U) (size_submod T)
    (size_mono T) (size_zero U) (size_zero T)
  refine Iff.trans ?_ e
  constructor
  · rintro ⟨x,h,z,r⟩
    exact ⟨x,⟨h,r⟩,z⟩
  rintro ⟨x,⟨h,r⟩,z⟩
  exact ⟨x,h,z,r⟩

end
end EPI.Matching
