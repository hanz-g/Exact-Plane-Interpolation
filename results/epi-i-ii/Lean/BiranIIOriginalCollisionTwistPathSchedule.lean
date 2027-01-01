import BiranIIOriginalCollisionPathTrace
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The explicit original path through every prescribed tuple of
twists k. Before N=max_i k_i, advance exactly the centres still below
their twist; at N advance *all* centres, and continue all afterwards.
The finite prefix uses every order j<k_i exactly once. -/
namespace BiranII.OriginalCollisionTwistPathSchedule
open OriginalCollisionPathTrace
open scoped BigOperators
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def originalCollisionTwistCutoff (k : I → ℕ) : ℕ := Finset.univ.sup k

def originalCollisionTwistPathOrder (k : I → ℕ) (t : ℕ) (i : I) : ℕ :=
  min t (k i) + (t - originalCollisionTwistCutoff k)

def originalCollisionTwistPathActive (k : I → ℕ) (t : ℕ) : Finset I :=
  if t < originalCollisionTwistCutoff k then Finset.univ.filter (fun i => t < k i)
  else Finset.univ

omit [DecidableEq I] in
theorem original_collision_twist_le_cutoff (k : I → ℕ) (i : I) :
    k i ≤ originalCollisionTwistCutoff k :=
  Finset.le_sup (f := k) (Finset.mem_univ i)

omit [DecidableEq I] in
theorem actual_original_collision_twist_path_zero (k : I → ℕ) :
    originalCollisionTwistPathOrder k 0 = fun _ => 0 := by
  funext i
  simp [originalCollisionTwistPathOrder]

omit [DecidableEq I] in
theorem actual_original_collision_twist_path_tail (k : I → ℕ) (t : ℕ)
    (ht : originalCollisionTwistCutoff k ≤ t) (i : I) :
    originalCollisionTwistPathOrder k t i = k i + (t-originalCollisionTwistCutoff k) := by
  unfold originalCollisionTwistPathOrder
  rw [min_eq_right ((original_collision_twist_le_cutoff k i).trans ht)]

omit [DecidableEq I] in
theorem actual_original_collision_twist_path_at_k (k : I → ℕ) :
    originalCollisionTwistPathOrder k (originalCollisionTwistCutoff k) = k ∧
      originalCollisionTwistPathActive k (originalCollisionTwistCutoff k) = Finset.univ := by
  constructor
  · funext i
    rw [actual_original_collision_twist_path_tail k _ le_rfl,Nat.sub_self,add_zero]
  · rw [originalCollisionTwistPathActive,ite_eq_right (lt_irrefl _)]

theorem actual_original_collision_twist_path_advance (k : I → ℕ) (t : ℕ) :
    originalCollisionTwistPathOrder k (t+1) =
      originalCollisionAdvance (originalCollisionTwistPathOrder k t)
        (originalCollisionTwistPathActive k t) := by
  funext i
  by_cases ht : t < originalCollisionTwistCutoff k
  · have hMem : i ∈ originalCollisionTwistPathActive k t ↔ t < k i := by
      simp [originalCollisionTwistPathActive,ht]
    by_cases hi : t < k i
    · rw [originalCollisionAdvance,ite_eq_left (hMem.mpr hi)]
      unfold originalCollisionTwistPathOrder
      rw [min_eq_left (Nat.succ_le_of_lt hi),min_eq_left hi.le]
      omega
    · rw [originalCollisionAdvance,ite_eq_right (fun h => hi (hMem.mp h))]
      unfold originalCollisionTwistPathOrder
      rw [min_eq_right (by omega : k i ≤ t+1),min_eq_right (Nat.le_of_not_gt hi)]
      omega
  · have hMem : i ∈ originalCollisionTwistPathActive k t := by
      rw [originalCollisionTwistPathActive,ite_eq_right ht]
      exact Finset.mem_univ i
    rw [originalCollisionAdvance,ite_eq_left hMem]
    have h : originalCollisionTwistCutoff k ≤ t := Nat.le_of_not_gt ht
    rw [actual_original_collision_twist_path_tail k _ (by omega),
      actual_original_collision_twist_path_tail k _ h]
    omega

omit [DecidableEq I] in
theorem actual_original_collision_twist_path_nonempty [Nonempty I] (k : I → ℕ) (t : ℕ) :
    (originalCollisionTwistPathActive k t).Nonempty := by
  by_cases ht : t < originalCollisionTwistCutoff k
  · rw [originalCollisionTwistPathActive,ite_eq_left ht]
    by_contra h
    have hLe (i : I) : k i ≤ t := by
      apply Nat.le_of_not_gt
      intro hi
      exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have hN : originalCollisionTwistCutoff k ≤ t :=
      Finset.sup_le (fun i _ => hLe i)
    omega
  · rw [originalCollisionTwistPathActive,ite_eq_right ht]
    exact Finset.univ_nonempty

omit [DecidableEq I] in
theorem actual_original_collision_twist_prefix_sum (k : I → ℕ) (c : I → ℕ → ℕ) :
    (∑ t ∈ Finset.range (originalCollisionTwistCutoff k),
      ∑ i : originalCollisionTwistPathActive k t,
        c i.val (originalCollisionTwistPathOrder k t i.val)) =
      ∑ i, ∑ t ∈ Finset.range (k i), c i t := by
  classical
  let N := originalCollisionTwistCutoff k
  have hAt (t : ℕ) (ht : t < N) :
      (∑ i : originalCollisionTwistPathActive k t,
        c i.val (originalCollisionTwistPathOrder k t i.val)) =
        ∑ i : I, if t < k i then c i t else 0 := by
    calc
      _ = ∑ i : originalCollisionTwistPathActive k t, c i.val t := by
        apply Finset.sum_congr rfl
        intro i _
        have hMem (j : I) : j ∈ originalCollisionTwistPathActive k t ↔ t < k j := by
          simp [originalCollisionTwistPathActive,show t < originalCollisionTwistCutoff k from ht]
        have hi : t < k i.val := (hMem i.val).mp i.property
        have hOrd : originalCollisionTwistPathOrder k t i.val = t := by
          unfold originalCollisionTwistPathOrder
          rw [min_eq_left hi.le,Nat.sub_eq_zero_of_le ht.le,add_zero]
        rw [hOrd]
      _ = ∑ i ∈ originalCollisionTwistPathActive k t, c i t :=
        Finset.sum_attach _ (fun i => c i t)
      _ = _ := by
        rw [originalCollisionTwistPathActive,ite_eq_left ht,Finset.sum_filter]
  calc
    _ = ∑ t ∈ Finset.range N, ∑ i : I, if t < k i then c i t else 0 :=
      Finset.sum_congr rfl fun t ht => hAt t (Finset.mem_range.mp ht)
    _ = ∑ i : I, ∑ t ∈ Finset.range N, if t < k i then c i t else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      have h : (Finset.range N).filter (fun t => t < k i) = Finset.range (k i) := by
        ext t
        simp only [Finset.mem_filter,Finset.mem_range]
        have hki : k i ≤ N := original_collision_twist_le_cutoff k i
        omega
      rw [h]

end
end BiranII.OriginalCollisionTwistPathSchedule
