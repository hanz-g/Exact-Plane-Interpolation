import BiranIIOriginalCollisionTwistPathSchedule
import BiranIIOriginalCollisionPathLossBeforeTwist
import BiranIIOriginalCollisionFullStepCorner
import BiranIIOriginalCollisionPathCommonRank
import BiranIITotals
import BiranIIFullRows

/-! Original Proposition 5.3, last assertion on the path bound itself.
Use the prescribed path through the tuple k, advance every centre at
that step, and continue until actual outer and inner exhaustion.
The sum before k costs at most the lower inner kernels, the middle
step is the exact full-subset maximum minus the next outer flag,
and later losses telescope to at most that flag dimension. -/
namespace BiranII.OriginalCollisionTwistPathBound
open Module LinearMap OriginalCollisionPathTrace OriginalCollisionPathStepRank
open OriginalCollisionPathCommonRank OriginalCollisionTwistPathSchedule
open OriginalCollisionPathLossBeforeTwist OriginalCollisionFullStepCorner
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem actual_original_collision_path_through_twists_bound
    {k V I : Type*} [Field k] [CharZero k] [Infinite k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Fintype I] [DecidableEq I] [Nonempty I] {C : I → Type*} [∀ i, Fintype (C i)]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (n : ∀ i,C i → ℕ) (p : ∀ i,C i → k × k)
    (hEx : ∀ i, ∃ q, exhausted (F i) (layerAt (n i) (p i)) q)
    (twist : I → ℕ) :
    let α := originalCollisionTwistPathOrder twist
    let A := originalCollisionTwistPathActive twist
    ∃ N : ℕ, originalCollisionTwistCutoff twist < N ∧
      ∃ r : ℕ → ℕ,
        (∀ t, originalCollisionStepMinimum F (fun i => layerAt (n i) (p i)) (α t) (A t) (r t)) ∧
        originalCollisionPathFlag F (α N) = ⊥ ∧
        (∀ i j, α N i ≤ j → innerSize (layerAt (n i) (p i)) j = 0) ∧
        ∃ B : Finset I,
          (∑ t ∈ Finset.range N, ((finrank k (originalCollisionPathFlag F (α t)) : ℤ) -
            finrank k (originalCollisionPathFlag F (α (t+1))) - r t)) ≤
            (∑ i, planeDim (n i) (p i) (twist i) : ℕ) +
              (finrank k (originalCollisionPathFlag F (originalCollisionAdvance twist B)) : ℤ) -
                ∑ i ∈ Finset.univ \ B, (innerSize (layerAt (n i) (p i)) (twist i) : ℤ) := by
  classical
  intro α A
  let J := fun i => layerAt (n i) (p i)
  let S := originalCollisionTwistCutoff twist
  choose q hq using hEx
  let Q := Finset.univ.sup q
  let N := S + Q + 1
  have hSN : S < N := by unfold N; omega
  have hStep (t : ℕ) : α (t+1) = originalCollisionAdvance (α t) (A t) :=
    actual_original_collision_twist_path_advance twist t
  have hk : α S = twist ∧ A S = Finset.univ := actual_original_collision_twist_path_at_k twist
  have hqN (i : I) : q i ≤ α N i := by
    have hi : q i ≤ Q := Finset.le_sup (f := q) (Finset.mem_univ i)
    have h : α N i = twist i + (N-S) :=
      actual_original_collision_twist_path_tail twist N hSN.le i
    rw [h]
    have hDiff : N-S = Q+1 := by
      dsimp only [N]
      omega
    rw [hDiff]
    omega
  have hEnd : originalCollisionPathFlag F (α N) = ⊥ := by
    obtain ⟨i⟩ := ‹Nonempty I›
    apply eq_bot_iff.mpr
    intro x hx
    have h := (mem_originalCollisionPathFlag F (α N) x).mp hx i
    rw [(exhaust_later (F i) (J i) (hq i) (hqN i)).1] at h
    exact h
  have hTail (i : I) (j : ℕ) (hj : α N i ≤ j) : innerSize (J i) j = 0 :=
    (exhaust_tail (F i) (J i) (hq i) ((hqN i).trans hj)).2
  obtain ⟨r,hr,_hFrame⟩ := actual_original_collision_path_same_frame_minima F J α A N
  let v := fun t => finrank k (originalCollisionPathFlag F (α t))
  let loss (t : ℕ) : ℤ := (v t : ℤ) - v (t+1) - r t
  have hPre : (∑ t ∈ Finset.range S, loss t) ≤
      (∑ t ∈ Finset.range S, ∑ i : A t, (α t i.val+1 - innerSize (J i.val) (α t i.val)) : ℕ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro t _
    have h := actual_original_collision_step_minimum_loss F J (α t) (A t) (r t) (hr t)
    rw [← hStep t] at h
    exact h
  have hPrefix :
      (∑ t ∈ Finset.range S, ∑ i : A t, (α t i.val+1 - innerSize (J i.val) (α t i.val))) =
        ∑ i, ∑ j ∈ Finset.range (twist i), (j+1 - innerSize (J i) j) :=
    actual_original_collision_twist_prefix_sum twist (fun i j => j+1-innerSize (J i) j)
  have hBeta (i : I) :
      (∑ j ∈ Finset.range (twist i), (j+1 - innerSize (J i) j)) = planeDim (n i) (p i) (twist i) := by
    have h1 := previous_size (n i) (p i) (twist i)
    have h2 := inner_sum (J i) (twist i)
    have h3 := sum_ceiling (twist i)
    have h4 :
        (∑ j ∈ Finset.range (twist i), (j+1-innerSize (J i) j)) +
          (∑ j ∈ Finset.range (twist i), innerSize (J i) j) =
            ∑ j ∈ Finset.range (twist i), (j+1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (inner_ceiling (J i) j))
    change finrank k (previous (J i) (twist i)) + planeDim (n i) (p i) (twist i) =
      tri (twist i) at h1
    omega
  rw [hPrefix,show (∑ i, ∑ j ∈ Finset.range (twist i), (j+1-innerSize (J i) j)) =
    ∑ i, planeDim (n i) (p i) (twist i) from Finset.sum_congr rfl (fun i _ => hBeta i)] at hPre
  have hTel (s : ℕ) :
      (∑ t ∈ Finset.range s, loss t) =
        (v 0 : ℤ) - v s - (∑ t ∈ Finset.range s,r t : ℕ) := by
    induction s with
    | zero => simp [loss]
    | succ s ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_add,ih]
      unfold loss
      ring
  have hPreEq := hTel S
  have hTot := hTel N
  have hVN : v N = 0 := by unfold v; rw [hEnd,finrank_bot]
  have hSpend : (∑ t ∈ Finset.range S,r t) + r S ≤ ∑ t ∈ Finset.range N,r t := by
    rw [← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => Nat.zero_le _)
  have hTotal : (∑ t ∈ Finset.range N,loss t) ≤
      (∑ i, planeDim (n i) (p i) (twist i) : ℕ) + (v S : ℤ) - r S := by omega
  have hFull : originalCollisionStepMinimum F J twist (Finset.univ : Finset I) (r S) := by
    have h := hr S
    rw [hk.1,hk.2] at h
    exact h
  obtain ⟨B,hB⟩ := (actual_original_collision_full_step_maximum F J twist (r S) hFull).2
  have hVS : v S = finrank k (originalCollisionPathFlag F twist) := by unfold v; rw [hk.1]
  change (finrank k (originalCollisionPathFlag F (originalCollisionAdvance twist B)) : ℤ) -
    (∑ i ∈ Finset.univ \ B, (innerSize (J i) (twist i) : ℤ)) =
      (finrank k (originalCollisionPathFlag F twist) : ℤ) - r S at hB
  rw [← hVS] at hB
  refine ⟨N,hSN,r,hr,hEnd,hTail,B,?_⟩
  change (∑ t ∈ Finset.range N,loss t) ≤
    (∑ i, planeDim (n i) (p i) (twist i) : ℕ) +
      (finrank k (originalCollisionPathFlag F (originalCollisionAdvance twist B)) : ℤ) -
        ∑ i ∈ Finset.univ \ B, (innerSize (J i) (twist i) : ℤ)
  omega

end
end BiranII.OriginalCollisionTwistPathBound
