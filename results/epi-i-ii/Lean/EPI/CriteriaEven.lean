import EPI.CriteriaFees

/-! Sum the length, energy and norm estimates over the even subset.
The maximizing sets for the two systems can be different. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {K I J : Type*} [Field K] (q : I → Cluster K)

variable [DecidableEq I] (X Y : Finset (Odd q)) (S T : Finset (Even q))

variable [Fintype I]

theorem even_lengths :
    (∑ i : Even q, jetLength (q i.val).v.w) ≤
      (∑ i : Even q, charges (orderAt q X Y S i.val)) + fee q S := by
  rw [pay_total,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [even_at]
  exact (even_charge _ i.property (i ∈ S)).1

theorem even_both :
    4*(∑ i : Even q, jetLength (q i.val).v.w) ≤
      (∑ i : Even q, energy (minus q X S i.val)) +
      (∑ i : Even q, energy (plus q Y T i.val)) +
      4*(fee q S + fee q T + ∑ i : Even q, near (q i.val).orders) := by
  rw [pay_total,pay_total]
  simp only [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [minus,plus,even_at,even_at,pay,pay]
  have a := (even_charge _ i.property (i ∈ S)).2
  have b := (even_charge _ i.property (i ∈ T)).2
  omega

theorem even_norm :
    4*(∑ i : Even q, original (q i.val).v) ≤
      ∑ i : Even q, energy (combine (minus q X S i.val) (plus q Y T i.val)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [minus,plus,even_at,even_at]
  exact even_projection _ i.property _ _

end
end EPI.Quartet.Criteria
