import BiranIIOriginalCollisionPathTrace
import BiranIIFatPoints
import BiranIIFilterRows

/-! In the actual normalized collision matrix the rows already read
vanish on the current *common* outer flag. Advancing a finite active
set adds exactly its next quotient rows. Consequently the rank gain
on the entire matrix is at least the rank on that current flag. -/
namespace BiranII.OriginalCollisionPathRows
open Module LinearMap OriginalCollisionPathTrace
open scoped BigOperators
set_option autoImplicit false
noncomputable section

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  {Z : I → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module k (Z i)]

def originalCollisionUsedRows
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (g : I → ∀ j, Layer k j ≃ₗ[k] Layer k j) (α : I → ℕ) : Submodule k V :=
  ⨅ i, ⨅ j : Fin (α i), ker (layerTest (F i) (J i) (g i) j.val)

def originalCollisionActiveRows
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (g : I → ∀ j, Layer k j ≃ₗ[k] Layer k j) (α : I → ℕ) (A : Finset I) :
    V →ₗ[k] (∀ i : A, Z i.val ⧸ previous (J i.val) (α i.val)) :=
  LinearMap.pi fun i => layerTest (F i.val) (J i.val) (g i.val) (α i.val)

theorem mem_originalCollisionUsedRows
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (g : I → ∀ j, Layer k j ≃ₗ[k] Layer k j) (α : I → ℕ) (x : V) :
    x ∈ originalCollisionUsedRows F J g α ↔
      ∀ i j, j < α i → layerTest (F i) (J i) (g i) j x = 0 := by
  simp only [originalCollisionUsedRows,Submodule.mem_iInf,mem_ker]
  exact ⟨fun h i j hj => h i ⟨j,hj⟩,fun h i j => h i j.val j.isLt⟩

theorem actual_original_collision_used_rows_zero
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (g : I → ∀ j, Layer k j ≃ₗ[k] Layer k j) :
    originalCollisionUsedRows F J g (fun _ => 0) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  apply (mem_originalCollisionUsedRows F J g _ x).mpr
  intro i j hj
  exact (Nat.not_lt_zero j hj).elim

theorem actual_original_collision_common_flag_in_used_rows
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (g : I → ∀ j, Layer k j ≃ₗ[k] Layer k j) (α : I → ℕ) :
    originalCollisionPathFlag F α ≤ originalCollisionUsedRows F J g α := by
  intro x hx
  apply (mem_originalCollisionUsedRows F J g α x).mpr
  intro i j hj
  have hz := (flag_membership (F i) (α i) x).mp
    ((mem_originalCollisionPathFlag F α x).mp hx i) j hj
  apply (layer_condition (F i) (J i) (g i) j x).mpr
  rw [hz]
  exact (movedKernel (J i) (g i) j).zero_mem

theorem actual_original_collision_used_rows_advance [DecidableEq I]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (g : I → ∀ j, Layer k j ≃ₗ[k] Layer k j) (α : I → ℕ) (A : Finset I) :
    originalCollisionUsedRows F J g (originalCollisionAdvance α A) =
      originalCollisionUsedRows F J g α ⊓ ker (originalCollisionActiveRows F J g α A) := by
  ext x
  rw [Submodule.mem_inf]
  constructor
  · intro hx
    have h := (mem_originalCollisionUsedRows F J g (originalCollisionAdvance α A) x).mp hx
    constructor
    · apply (mem_originalCollisionUsedRows F J g α x).mpr
      intro i j hj
      apply h i j
      unfold originalCollisionAdvance
      split <;> omega
    · apply mem_ker.mpr
      funext i
      exact h i.val (α i.val) (by
        rw [originalCollisionAdvance,ite_eq_left i.property]
        exact Nat.lt_succ_self _)
  · rintro ⟨hx,hA⟩
    apply (mem_originalCollisionUsedRows F J g (originalCollisionAdvance α A) x).mpr
    intro i j hj
    have h := (mem_originalCollisionUsedRows F J g α x).mp hx
    by_cases hi : i ∈ A
    · rw [originalCollisionAdvance,ite_eq_left hi] at hj
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl|hlt
      · exact congrFun (mem_ker.mp hA) ⟨i,hi⟩
      · exact h i j hlt
    · rw [originalCollisionAdvance,ite_eq_right hi] at hj
      exact h i j hj

theorem actual_original_collision_path_rank_increment [DecidableEq I] [FiniteDimensional k V]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (g : I → ∀ j, Layer k j ≃ₗ[k] Layer k j) (α : I → ℕ) (A : Finset I) :
    finrank k (range ((originalCollisionActiveRows F J g α A).domRestrict
      (originalCollisionPathFlag F α))) +
      finrank k (originalCollisionUsedRows F J g (originalCollisionAdvance α A)) ≤
        finrank k (originalCollisionUsedRows F J g α) := by
  let R := originalCollisionActiveRows F J g α A
  let U := originalCollisionUsedRows F J g α
  have h := image_kernel R U
  have hNext : originalCollisionUsedRows F J g (originalCollisionAdvance α A) =
      U ⊓ ker R := actual_original_collision_used_rows_advance F J g α A
  have hLe : finrank k ((originalCollisionPathFlag F α).map R) ≤ finrank k (U.map R) :=
    Submodule.finrank_mono (Submodule.map_mono
      (actual_original_collision_common_flag_in_used_rows F J g α))
  change finrank k (range (R.domRestrict (originalCollisionPathFlag F α))) +
    finrank k (originalCollisionUsedRows F J g (originalCollisionAdvance α A)) ≤ finrank k U
  rw [range_domRestrict,hNext]
  omega

theorem actual_original_collision_path_rank_sum [DecidableEq I] [FiniteDimensional k V]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (J : ∀ i j, Layer k j →ₗ[k] Z i)
    (g : I → ∀ j, Layer k j ≃ₗ[k] Layer k j)
    (α : ℕ → I → ℕ) (A : ℕ → Finset I) (r : ℕ → ℕ) (N : ℕ)
    (h0 : α 0 = fun _ => 0)
    (hStep : ∀ t < N, α (t+1) = originalCollisionAdvance (α t) (A t))
    (hRank : ∀ t < N,
      r t ≤ finrank k (range ((originalCollisionActiveRows F J g (α t) (A t)).domRestrict
        (originalCollisionPathFlag F (α t))))) :
    (∑ t ∈ Finset.range N, r t) + finrank k (originalCollisionUsedRows F J g (α N)) ≤ finrank k V := by
  suffices h : ∀ n ≤ N,
      (∑ t ∈ Finset.range n, r t) + finrank k (originalCollisionUsedRows F J g (α n)) ≤ finrank k V
    from h N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    rw [h0,actual_original_collision_used_rows_zero,finrank_top,Finset.range_zero,Finset.sum_empty,zero_add]
  | succ n ih =>
    intro hn
    have ht : n < N := Nat.lt_of_succ_le hn
    have hPast := ih (Nat.le_of_lt ht)
    have hNow := actual_original_collision_path_rank_increment F J g (α n) (A n)
    rw [← hStep n ht] at hNow
    have hR := hRank n ht
    rw [Finset.sum_range_succ]
    omega

end
end BiranII.OriginalCollisionPathRows
