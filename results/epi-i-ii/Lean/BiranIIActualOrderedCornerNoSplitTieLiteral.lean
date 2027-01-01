import BiranIIActualOrderedCornerNoSplitTie

namespace BiranII.Literal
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

theorem literal_corner_ordered_blocks_no_split_tie
    (r : ∀ i, V →ₗ[k] S i) (block : ι → τ) (c : ι → ℤ)
    (hc : ∀ i, 0 ≤ c i)
    (hh : ∀ A B, blockCount block A = blockCount block B → outerCount r A = outerCount r B)
    (u : ℤ) (h : maximumAt (corner (outerCount r) c) u) :
    ∃ J : Finset ι, corner (outerCount r) c J = u ∧
      (∀ i ∈ J, c i ≠ 0) ∧
      (∀ i ∈ J, ∀ j, block i = block j → c i ≤ c j → j ∈ J) :=
  BiranII.actual_corner_ordered_blocks_no_split_tie r block c hc hh u h
end
end BiranII.Literal
