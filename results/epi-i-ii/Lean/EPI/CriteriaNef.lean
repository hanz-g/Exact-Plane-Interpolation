import EPI.CriteriaCommon

/-! Part II Theorem 10.1 and Corollary 10.3 in the numerical intersection formulation. All
degrees hold on one principal open of the original marks. The auxiliary centers for the two nef
tests remain fixed. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

open EPI.Collision EPIShared.ActualAtSitesMatrix
variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J]
  (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (keep : I → Bool)

theorem individual_tests (hp : Function.Injective u) (g : Heights q)
    (v : Numerical n q (count J keep)) (a : Lists q (NefPair u n q keep))
    (L : Type*) [Field L] [CharZero L] :
    Simultaneous L (totalWeight n q) := by
  classical
  refine same_tuple L _ (all_degrees u n q _ hp g v ?_ L)
  exact ⟨fun X S => test_of_nef u n q keep hp (a.1 X S),
    fun Y T => test_of_nef u n q keep hp (a.2 Y T)⟩

theorem finite_tests (hp : Function.Injective u) (g : Heights q) {k : ℕ}
    (v : Numerical n q k) (a : Lists q (TwoRanks u n q k))
    (L : Type*) [Field L] [CharZero L] : Simultaneous L (totalWeight n q) := by
  classical
  exact same_tuple L _ (finite_criterion u n q _ hp g v a L)

theorem even_quartets (hp : Function.Injective u)
    (g : ∀ i, (q i).v.core.even = true)
    (v : (2*(∑ i, near (q i).orders) + total n + count J keep)^2 ≤ normSq (totalWeight n q))
    (a : ∀ S, NefPair u n q keep (orderAt q ∅ ∅ S))
    (L : Type*) [Field L] [CharZero L] : Simultaneous L (totalWeight n q) := by
  have h : Heights q := fun i t => by rw [g i] at t; contradiction
  let _ : IsEmpty (Odd q) := ⟨fun i => by
    have b := i.property.1
    rw [g i.val] at b
    contradiction⟩
  have e (s : Finset (Odd q)) : s = ∅ := Finset.eq_empty_of_forall_notMem fun i => isEmptyElim i
  have y : Numerical n q (count J keep) := by
    rw [Numerical,Fintype.card_eq_zero,mul_zero,add_zero]
    exact v
  refine individual_tests u n q keep hp h y ⟨?_,?_⟩ L
  · intro X S
    rw [e X]
    exact a S
  · intro Y T
    rw [e Y]
    exact a T

end
end EPI.Quartet.Criteria
