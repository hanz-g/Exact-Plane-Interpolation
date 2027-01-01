import EPI.CriteriaEven

/-! Sum the odd bounds over disjoint sets. The coefficient eight accounts
for the four times the number of odd indices in the hypothesis. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {K I J : Type*} [Field K] (q : I → Cluster K)

variable [DecidableEq I] (X Y : Finset (Odd q)) (S T : Finset (Even q))

variable [Fintype I]

variable (h : Disjoint X Y)
include h

omit [Fintype I] in
theorem odd_bounds (i : Odd q) :
    jetLength (q i.val).v.w ≤ charges (minus q X S i.val) ∧
    jetLength (q i.val).v.w ≤ charges (plus q Y T i.val) + addRows q Y i ∧
    4*jetLength (q i.val).v.w ≤ energy (minus q X S i.val) + energy (plus q Y T i.val) +
      4*(addRows q Y i + leftOver q X Y i + near (q i.val).orders) + 8 := by
  rw [odd_minus,odd_plus]
  exact odd_charge _ i.property.1 i.property.2 _ _
    (fun a => Finset.disjoint_left.mp h a.1 a.2)

theorem odd_lengths :
    (∑ i : Odd q, jetLength (q i.val).v.w) ≤
      (∑ i : Odd q, charges (minus q X S i.val)) ∧
    (∑ i : Odd q, jetLength (q i.val).v.w) ≤
      (∑ i : Odd q, charges (plus q Y T i.val)) + inserted q Y := by
  rw [added_total,← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum (fun i _ => (odd_bounds q X Y S T h i).1),
    Finset.sum_le_sum (fun i _ => (odd_bounds q X Y S T h i).2.1)⟩

theorem odd_both :
    4*(∑ i : Odd q, jetLength (q i.val).v.w) ≤
      (∑ i : Odd q, energy (minus q X S i.val)) +
      (∑ i : Odd q, energy (plus q Y T i.val)) +
      4*(inserted q Y + spare (capacity q) X Y + ∑ i : Odd q, near (q i.val).orders) +
      8*Fintype.card (Odd q) := by
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (odd_bounds q X Y S T h i).2.2)
  rw [added_total,left_total]
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,Nat.mul_comm _ 8] using b

theorem odd_norm :
    4*(∑ i : Odd q, original (q i.val).v) ≤
      ∑ i : Odd q, energy (combine (minus q X S i.val) (plus q Y T i.val)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [odd_minus,odd_plus]
  exact odd_projection _ i.property.1 i.property.2 _ _ (fun a => Finset.disjoint_left.mp h a.1 a.2)

end
end EPI.Quartet.Criteria
