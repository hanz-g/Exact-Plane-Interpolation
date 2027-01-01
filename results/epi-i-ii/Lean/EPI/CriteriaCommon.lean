import EPI.CriteriaPlane
import EPI.CriticalTests

/-! The all-degree quantifier can use a single nonempty principal open,
even for an empty list. Only the two adjacent cutoffs are needed. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

open EPIShared.ActualAtSitesMatrix EPI.Leading

def Simultaneous (L : Type*) [Field L] {ι : Type*} [Fintype ι] (w : ι → ℕ) :=
  principalGood (fun p : ι → L × L => Function.Injective p ∧ ∀ k, planeExact w p k)

theorem same_tuple (L : Type*) [Field L] [CharZero L] {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (e : ∀ d : ℕ, genericExact L w (d+1)) : Simultaneous L w := by
  obtain ⟨k,h⟩ := critical_exists (jetLength w)
  have a : genericExact L w k := by
    cases k with
    | zero =>
      apply generic_of_one w (fun _ => (0,0)) 0
      rw [planeExact,← filtered_rank,filtered_zero,finrank_bot]
      exact (Nat.zero_sub _).symm
    | succ k => exact e k
  obtain ⟨P,u,y⟩ := common_open a (e k)
  refine ⟨P,u,fun p q => ?_⟩
  obtain ⟨⟨i,t⟩,_,v⟩ := y p q
  exact ⟨i,(all_cutoffs_iff h).mpr ⟨t,fun _ => v⟩⟩

end
end EPI.Quartet.Criteria
