import BiranIIOriginalCollisionPathRows
import BiranIIFixedTwistNormalized

/-! Use the already verified normalized *full* moving matrix on the
same family. Its generic kernel, by the existing divided_bound with
an actual finite cutoff, is no larger than the kernel of all initial
rows. That kernel is contained in the rows used by any finite path.
No rank assumption on a substitute finite matrix is introduced. -/
namespace BiranII.OriginalCollisionPathFormalBound
open Module LinearMap OriginalCollisionPathTrace OriginalCollisionPathRows
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem actual_original_collision_formal_used_rows_bound
    {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Fintype I] {Z : I → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module k (Z i)]
    [∀ i, FiniteDimensional k (Z i)]
    (L : Type*) [Field L] [Algebra (PowerSeries k) L] [IsFractionRing (PowerSeries k) L]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (g : I → ∀ j, Layer k j ≃ₗ[k] Layer k j) (α : I → ℕ) :
    finrank L (ker (genericMap L (FixedTwist.full F J g))) ≤
      finrank k (originalCollisionUsedRows F J g α) := by
  obtain ⟨q,hq⟩ := FixedTwist.choose_cutoff J
  have h := FixedTwist.divided_bound F J g q L hq
  have hLe : FixedTwist.limitSpace F (fun i => movedKernel (J i) (g i)) ≤
      originalCollisionUsedRows F J g α := by
    intro x hx
    apply (mem_originalCollisionUsedRows F J g α x).mpr
    intro i j _
    exact (layer_condition (F i) (J i) (g i) j x).mpr (hx i j)
  have hL := Submodule.finrank_mono hLe
  omega

theorem actual_original_collision_formal_path_bound
    {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Fintype I] [DecidableEq I] {Z : I → Type*} [∀ i, AddCommGroup (Z i)]
    [∀ i, Module k (Z i)] [∀ i, FiniteDimensional k (Z i)]
    (L : Type*) [Field L] [Algebra (PowerSeries k) L] [IsFractionRing (PowerSeries k) L]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (g : I → ∀ j, Layer k j ≃ₗ[k] Layer k j)
    (α : ℕ → I → ℕ) (A : ℕ → Finset I) (r : ℕ → ℕ) (N : ℕ)
    (h0 : α 0 = fun _ => 0)
    (hStep : ∀ t < N, α (t+1) = originalCollisionAdvance (α t) (A t))
    (hRank : ∀ t < N,
      r t ≤ finrank k (range ((originalCollisionActiveRows F J g (α t) (A t)).domRestrict
        (originalCollisionPathFlag F (α t))))) :
    (∑ t ∈ Finset.range N,r t) + finrank L (ker (genericMap L (FixedTwist.full F J g))) ≤
      finrank k V := by
  have h := actual_original_collision_path_rank_sum F J g α A r N h0 hStep hRank
  have hF := actual_original_collision_formal_used_rows_bound L F J g (α N)
  omega

end
end BiranII.OriginalCollisionPathFormalBound
