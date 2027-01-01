import BiranIIOriginalCollisionPathTrace
import BiranIIExhaust
import BiranIIFullRows
import BiranIIDefectBound
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The printed two sums in the original simultaneous collision bound
are literal telescoping sums. Along a path the inner rows of a given
centre are used exactly once in increasing order. At the printed
stopping condition their total is the full native jet length.
Consequently the two excesses are the same actual rank minus the
sum of the simultaneous step minima. -/
namespace BiranII.OriginalCollisionPathBoundSums
open Module LinearMap OriginalCollisionPathTrace
open scoped BigOperators
set_option autoImplicit false
noncomputable section

def originalCollisionPaidInnerRows {I : Type*} [Fintype I]
    (c : I → ℕ → ℕ) (α : I → ℕ) : ℕ :=
  ∑ i, ∑ j ∈ Finset.range (α i), c i j

theorem actual_original_collision_paid_inner_advance
    {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℕ → ℕ) (α : I → ℕ) (A : Finset I) :
    originalCollisionPaidInnerRows c (originalCollisionAdvance α A) =
      originalCollisionPaidInnerRows c α + ∑ i : A, c i.val (α i.val) := by
  have h (i : I) : (∑ j ∈ Finset.range (originalCollisionAdvance α A i), c i j) =
      (∑ j ∈ Finset.range (α i), c i j) + if i ∈ A then c i (α i) else 0 := by
    by_cases hi : i ∈ A
    · rw [originalCollisionAdvance,ite_eq_left hi,ite_eq_left hi,Finset.sum_range_succ]
    · rw [originalCollisionAdvance,ite_eq_right hi,ite_eq_right hi,add_zero]
  have hA : Finset.univ.filter (fun i => i ∈ A) = A := by ext i; simp
  unfold originalCollisionPaidInnerRows
  calc
    _ = ∑ i, ((∑ j ∈ Finset.range (α i), c i j) + if i ∈ A then c i (α i) else 0) :=
      Finset.sum_congr rfl (fun i _ => h i)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,hA]
      exact congrArg (fun a : ℕ => (∑ i, ∑ j ∈ Finset.range (α i), c i j) + a)
        (Finset.sum_attach A (fun i => c i (α i))).symm

theorem actual_original_collision_paid_inner_path
    {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℕ → ℕ) (α : ℕ → I → ℕ) (A : ℕ → Finset I) (N : ℕ)
    (h0 : α 0 = fun _ => 0)
    (hStep : ∀ t < N, α (t+1) = originalCollisionAdvance (α t) (A t)) :
    (∑ t ∈ Finset.range N, ∑ i : A t, c i.val (α t i.val)) =
      originalCollisionPaidInnerRows c (α N) := by
  suffices h : ∀ n ≤ N,
      (∑ t ∈ Finset.range n, ∑ i : A t, c i.val (α t i.val)) =
        originalCollisionPaidInnerRows c (α n) from h N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    simp [h0,originalCollisionPaidInnerRows]
  | succ n ih =>
    intro hn
    have ht : n < N := Nat.lt_of_succ_le hn
    rw [Finset.sum_range_succ,ih (Nat.le_of_lt ht),hStep n ht,
      actual_original_collision_paid_inner_advance]

theorem actual_original_collision_inner_rows_exhausted
    {k : Type*} [Field k] [Infinite k] {I : Type*} [Fintype I]
    (n : I → ℕ) (p : I → k × k) (hp : Function.Injective p) (a : ℕ)
    (ht : ∀ j ≥ a, innerSize (layerAt n p) j = 0) :
    (∑ j ∈ Finset.range a, innerSize (layerAt n p) j) = jetLength n := by
  obtain ⟨d,hd⟩ := exhaust_inner n p hp
  let q := max a d
  have hq : previous (layerAt n p) q = ⊤ :=
    by
      apply top_unique
      rw [← hd]
      exact previous_mono (layerAt n p) (le_max_right a d)
  have hSum : (∑ j ∈ Finset.range q, innerSize (layerAt n p) j) = jetLength n := by
    rw [inner_sum,hq,finrank_top,target_dimension]
  have ha : a ≤ q := le_max_left _ _
  rw [← Nat.add_sub_of_le ha,Finset.sum_range_add] at hSum
  have hz : (∑ j ∈ Finset.range (q-a), innerSize (layerAt n p) (a+j)) = 0 :=
    Finset.sum_eq_zero (fun j _ => ht _ (by omega))
  rw [hz,add_zero] at hSum
  exact hSum

theorem actual_original_collision_two_path_sums
    {k V I : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Fintype I] [DecidableEq I]
    {C : I → Type*} [∀ i, Fintype (C i)]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (n : ∀ i,C i → ℕ) (p : ∀ i,C i → k × k)
    (hp : ∀ i, Function.Injective (p i))
    (α : ℕ → I → ℕ) (A : ℕ → Finset I) (r : ℕ → ℕ) (N : ℕ)
    (h0 : α 0 = fun _ => 0)
    (hStep : ∀ t < N, α (t+1) = originalCollisionAdvance (α t) (A t))
    (hEnd : originalCollisionPathFlag F (α N) = ⊥)
    (hTail : ∀ i j, α N i ≤ j → innerSize (layerAt (n i) (p i)) j = 0) :
    (∑ t ∈ Finset.range N, ((finrank k (originalCollisionPathFlag F (α t)) : ℤ) -
      finrank k (originalCollisionPathFlag F (α (t+1))) - r t)) =
      (finrank k V : ℤ) - (∑ t ∈ Finset.range N,r t : ℕ) ∧
    (∑ t ∈ Finset.range N, (((∑ i : A t, innerSize (layerAt (n i.val) (p i.val)) (α t i.val) : ℕ) : ℤ)
      - r t)) = (jetLength (allOrders n) : ℤ) - (∑ t ∈ Finset.range N,r t : ℕ) := by
  classical
  let v := fun t => finrank k (originalCollisionPathFlag F (α t))
  have hV0 : v 0 = finrank k V := by
    unfold v
    rw [h0]
    have he : originalCollisionPathFlag F (fun _ => 0) = ⊤ := by
      ext x
      rw [mem_originalCollisionPathFlag]
      simp [orderFlag]
    rw [he,finrank_top]
  have hVN : v N = 0 := by unfold v; rw [hEnd,finrank_bot]
  have hOuter (s : ℕ) : (∑ t ∈ Finset.range s, ((v t : ℤ) - v (t+1) - r t)) =
      (v 0 : ℤ) - v s - (∑ t ∈ Finset.range s,r t : ℕ) := by
    induction s with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_add,ih]; ring
  have hPaid := actual_original_collision_paid_inner_path
    (fun i j => innerSize (layerAt (n i) (p i)) j) α A N h0 hStep
  have hTotal : originalCollisionPaidInnerRows (fun i j => innerSize (layerAt (n i) (p i)) j) (α N) =
      jetLength (allOrders n) := by
    unfold originalCollisionPaidInnerRows
    calc
      _ = ∑ i, jetLength (n i) := Finset.sum_congr rfl (fun i _ =>
        actual_original_collision_inner_rows_exhausted (n i) (p i) (hp i) (α N i) (hTail i))
      _ = _ := (length_sigma n).symm
  refine ⟨?_,?_⟩
  · have h := hOuter N
    rw [hV0,hVN,Nat.cast_zero,sub_zero] at h
    exact h
  · rw [Finset.sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,hPaid,hTotal]

end
end BiranII.OriginalCollisionPathBoundSums
