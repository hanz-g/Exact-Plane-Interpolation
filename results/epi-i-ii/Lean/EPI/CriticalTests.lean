import EPI.ModularCriterion
import MainIActualJetAssembly

/-!
The critical cutoffs for both manuscripts. A fixed tuple works in every
degree if and only if it passes the lower test and, in the nonsquare
case, the upper test. This fact also holds in positive characteristic.
-/
namespace EPIShared.ActualAtSitesMatrix
open BiranII PaperOneEndpoints Module LinearMap
noncomputable section
set_option autoImplicit false
variable {ι K : Type*} [Field K] {n : ι → ℕ} {p : ι → K × K} {k d : ℕ}

/-- Include the homogeneous layers of cutoffs i ≤ j without changing a jet. -/
theorem include_cutoff {i j : ℕ} (h : i ≤ j) (n : ι → ℕ) (p : ι → K × K) :
    ∃ e : Lower K i → Lower K j, Function.Injective e ∧
      ∀ v, atSites n p j (e v) = atSites n p i v := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨id,Function.injective_id,fun _ => rfl⟩
  | succ j _ ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨fun v => Fin.snoc (α := fun l : Fin (j+1) => Layer K l.val) (f v) 0,?_,?_⟩
    · intro x y xy
      apply hf
      funext l
      simpa only [Fin.snoc_castSucc] using congrFun xy l.castSucc
    · intro v
      rw [split_sites]
      simp only [Fin.snoc_castSucc,Fin.snoc_last,LinearMap.coprod_apply,map_zero,add_zero,he]

variable [Fintype ι]

theorem planeExact_of_injective (h : Function.Injective (atSites n p d))
    (hd : tri d ≤ jetLength n) : planeExact n p d :=
  ((space_empty n p d).mpr h).trans (Nat.sub_eq_zero_of_le hd).symm

theorem planeExact_of_surjective (h : Function.Surjective (atSites n p d)) :
    planeExact n p d := by
  have eq := (atSites n p d).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr h,finrank_top,target_dimension,lower_dimension] at eq
  unfold planeExact planeDim
  omega

theorem bijective_of_square (h : planeExact n p k) (hs : tri k = jetLength n) :
    Function.Bijective (atSites n p k) :=
  ⟨(space_empty _ p k).mp (h.trans (Nat.sub_eq_zero_of_le hs.le)),space_onto _ p k hs.ge h⟩

theorem all_cutoffs_iff (hc : critical (jetLength n) k) :
    (∀ d : ℕ, planeExact n p d) ↔ planeExact n p k ∧
      (tri k < jetLength n → planeExact n p (k+1)) := by
  refine ⟨fun e => ⟨e k,fun _ => e (k+1)⟩,?_⟩
  rintro ⟨lo,up⟩ d
  by_cases h : d ≤ k
  · obtain ⟨e,he,eq⟩ := include_cutoff h n p
    have low := (space_empty n p k).mp (lo.trans (Nat.sub_eq_zero_of_le hc.1))
    apply planeExact_of_injective _ ((tri_mono h).trans hc.1)
    exact fun x y hxy => he (low ((eq x).trans (hxy.trans (eq y).symm)))
  · apply planeExact_of_surjective
    have lift {l : ℕ} (le : l ≤ d) (s : Function.Surjective (atSites n p l)) :
        Function.Surjective (atSites n p d) := by
      obtain ⟨e,_,eq⟩ := include_cutoff le n p
      intro y
      obtain ⟨x,hx⟩ := s y
      exact ⟨e x,(eq x).trans hx⟩
    rcases hc.1.eq_or_lt with hs|hs
    · exact lift (Nat.le_of_not_ge h) (bijective_of_square lo hs).2
    · exact lift (Nat.lt_of_not_ge h) (space_onto _ _ _ hc.2.le (up hs))

/-- We do not require the two primes, or the marked points, to agree. -/
def CriticalPrime (n : ι → ℕ) (k : ℕ) : Prop :=
  PrimeTest n k ∧ (tri k < jetLength n → PrimeTest n (k+1))

theorem primeTest_of_planeExact (h : planeExact n p d) : PrimeTest n d :=
  (primeTest_iff_fullMinor n d).mpr (fullMinor_of_exact h)

variable [CharZero K]

theorem criticalWitnesses_iff_prime (hc : critical (jetLength n) k) :
    CriticalWitnesses K n ↔ CriticalPrime n k := by
  constructor
  · rintro ⟨l,hl,⟨p,hp⟩,upper⟩
    obtain rfl := critical_unique hl hc
    refine ⟨primeTest_of_planeExact (planeExact_of_injective hp hl.1),fun lt => ?_⟩
    obtain ⟨q,hq⟩ := upper lt
    exact primeTest_of_planeExact (planeExact_of_surjective hq)
  · rintro ⟨lo,up⟩
    obtain ⟨p,_,hp⟩ := generic_witness ((genericExact_iff_primeTest (K := K) n k).mpr lo)
    refine ⟨k,hc,⟨p,(space_empty _ p k).mp (hp.trans (Nat.sub_eq_zero_of_le hc.1))⟩,fun lt => ?_⟩
    obtain ⟨q,_,hq⟩ := generic_witness
      ((genericExact_iff_primeTest (K := K) n (k+1)).mpr (up lt))
    exact ⟨q,space_onto n q _ hc.2.le hq⟩

/-- One principal open in the original label space suffices for all degrees. -/
theorem critical_principal (hc : critical (jetLength n) k) (h : CriticalPrime n k) :
    principalGood fun p : ι → K × K => Function.Injective p ∧ ∀ d, planeExact n p d := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  have lo := (genericExact_iff_primeTest (K := K) n k).mpr h.1
  by_cases lt : tri k < jetLength n
  · have up := (genericExact_iff_primeTest (K := K) n (k+1)).mpr (h.2 lt)
    obtain ⟨P,hP,he⟩ := common_open lo up
    exact ⟨P,hP,fun p hp => ⟨(he p hp).1.1,(all_cutoffs_iff hc).mpr
      ⟨(he p hp).1.2,fun _ => (he p hp).2.2⟩⟩⟩
  · obtain ⟨P,hP,he⟩ := lo
    exact ⟨P,hP,fun p hp => ⟨(he p hp).1,(all_cutoffs_iff hc).mpr
      ⟨(he p hp).2,fun bad => (lt bad).elim⟩⟩⟩

theorem generic_all_cutoffs (hc : critical (jetLength n) k) (h : CriticalPrime n k)
    (d : ℕ) : genericExact K n d := by
  obtain ⟨P,hP,he⟩ := critical_principal (K := K) hc h
  exact ⟨P,hP,fun p hp => ⟨(he p hp).1,(he p hp).2 d⟩⟩

/-- A certificate for the glued configuration follows from independent
certificates for the inner and outer systems. Reduction is applied *after*
the characteristic-zero replacement theorem. -/
theorem primeTest_replacement {α : Type*} [Fintype α] (m : α → ℕ) (D : ℕ)
    (hc : critical (jetLength n) k) (inner : CriticalPrime n k)
    (lo : PrimeTest (Sum.elim m (fun _ : Unit => k)) (D+1))
    (up : tri k < jetLength n → PrimeTest (Sum.elim m (fun _ : Unit => k+1)) (D+1)) :
    PrimeTest (Sum.elim m n) (D+1) := by
  rw [← genericExact_iff_primeTest (K := ℚ)]
  apply generic_replacement m n D hc (generic_all_cutoffs hc inner k)
    (generic_all_cutoffs hc inner (k+1))
  · exact (genericExact_iff_primeTest _ _).mpr lo
  · exact fun lt => (genericExact_iff_primeTest _ _).mpr (up lt)

end
end EPIShared.ActualAtSitesMatrix
