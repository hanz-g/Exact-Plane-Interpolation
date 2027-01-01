import EPI.CriteriaWitness

/-! Exact two-system index identity (10.4), for the original
maximizing polynomial systems. The finite lengths and fees are kept
exact; no Numerical budget, nef test or asymptotic estimate is
assumed. The native H²=0 signed row identifies the displayed
h⁰+length−tri as h¹ when positive. -/
namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open EPI.Collision EPIShared.ActualAtSitesMatrix
open Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq I]

omit [Fintype I] in
private theorem original_even_charge_exact
    (q : I → Cluster K) (X Y : Finset (Odd q)) (S : Finset (Even q)) (i : Even q) :
    charges (orderAt q X Y S i.val) + 2*pay q S i =
      jetLength (q i.val).v.w + (q i.val).v.core.b + (if i ∈ S then 1 else 0) := by
  classical
  have hStored := stored (q i.val)
  rw [Core.defect,ite_eq_left i.property] at hStored
  have hHt := height_even (q i.val) i.property
  have hUp := up_length (q i.val)
  rw [even_at]
  unfold pay
  split_ifs <;> omega

private theorem original_even_length_exact
    (q : I → Cluster K) (X Y : Finset (Odd q)) (S : Finset (Even q)) :
    (∑ i : Even q, charges (orderAt q X Y S i.val)) + 2*fee q S =
      (∑ i : Even q, jetLength (q i.val).v.w) +
      (∑ i : Even q, (q i.val).v.core.b) + S.card := by
  classical
  rw [pay_total,Finset.mul_sum,← Finset.sum_add_distrib]
  calc
    _ = ∑ i : Even q, (jetLength (q i.val).v.w + (q i.val).v.core.b +
        (if i ∈ S then 1 else 0)) :=
      Finset.sum_congr rfl (fun i _ => original_even_charge_exact q X Y S i)
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      have hCard : (∑ i : Even q, if i ∈ S then (1 : ℕ) else 0) = S.card := by
        rw [← Finset.sum_filter]
        simp
      rw [hCard]

private theorem original_odd_minus_length_exact
    (q : I → Cluster K) (X : Finset (Odd q)) (S : Finset (Even q)) :
    (∑ i : Odd q, charges (minus q X S i.val)) =
      (∑ i : Odd q, jetLength (q i.val).v.w) +
        ∑ i ∈ X, ((q i.val).v.core.h+1) := by
  classical
  have h (i : Odd q) :
      charges (minus q X S i.val) =
        jetLength (q i.val).v.w +
          (if i ∈ X then (q i.val).v.core.h+1 else 0) := by
    have hStored := stored (q i.val)
    rw [Core.defect,i.property.1,ite_eq_right (by decide)] at hStored
    have hUp := up_length (q i.val)
    rw [odd_minus]
    split_ifs <;> omega
  calc
    _ = ∑ i : Odd q, (jetLength (q i.val).v.w +
          (if i ∈ X then (q i.val).v.core.h+1 else 0)) :=
      Finset.sum_congr rfl (fun i _ => h i)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp

private theorem original_odd_plus_length_exact
    (q : I → Cluster K) (Y : Finset (Odd q)) (T : Finset (Even q)) :
    (∑ i : Odd q, charges (plus q Y T i.val)) + inserted q Y =
      ∑ i : Odd q, jetLength (q i.val).v.w := by
  classical
  rw [added_total,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hStored := stored (q i.val)
  rw [Core.defect,i.property.1,ite_eq_right (by decide)] at hStored
  have hDown := down_length (q i.val) i.property.2
  rw [odd_plus]
  unfold addRows
  split_ifs <;> omega

theorem actual_original_modified_length_identities
    (n : J → ℕ) (q : I → Cluster K)
    (X Y : Finset (Odd q)) (S T : Finset (Even q)) (hHeights : Heights q) :
    jetLength (vector n (minus q X S)) + 2*fee q S =
      jetLength (totalWeight n q) + (∑ i : Even q, (q i.val).v.core.b) + S.card +
        (∑ i ∈ X, ((q i.val).v.core.h+1)) ∧
    jetLength (vector n (plus q Y T)) + 2*fee q T + inserted q Y =
      jetLength (totalWeight n q) + (∑ i : Even q, (q i.val).v.core.b) + T.card := by
  classical
  have hE₁ : (∑ i : Even q, charges (minus q X S i.val)) + 2*fee q S =
      (∑ i : Even q, jetLength (q i.val).v.w) +
      (∑ i : Even q, (q i.val).v.core.b) + S.card :=
    original_even_length_exact q X ∅ S
  have hE₂ : (∑ i : Even q, charges (plus q Y T i.val)) + 2*fee q T =
      (∑ i : Even q, jetLength (q i.val).v.w) +
      (∑ i : Even q, (q i.val).v.core.b) + T.card :=
    original_even_length_exact q ∅ Y T
  have hO₁ := original_odd_minus_length_exact q X S
  have hO₂ := original_odd_plus_length_exact q Y T
  constructor
  · rw [new_length,total_length,partition q hHeights (fun i => charges (minus q X S i)),
      partition q hHeights (fun i => jetLength (q i).v.w)]
    omega
  · rw [new_length,total_length,partition q hHeights (fun i => charges (plus q Y T i)),
      partition q hHeights (fun i => jetLength (q i).v.w)]
    omega

variable [CharZero K]

theorem actual_original_special_maxima_exact_defect_sum
    (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d : ℕ)
    (X Y : Finset (Odd q)) (S T : Finset (Even q)) (hHeights : Heights q)
    (hMinus : dimensions u n q (minus q X S) (d+1) =
      best u n q d X ∅ + fee q S)
    (hPlus : dimensions u n q (plus q Y T) (d+1) =
      best u n q d ∅ Y + fee q T)
    (hPos : 0 < defect u n q d Y)
    (hSpecialMinus : 0 < dimensions u n q (minus q X S) (d+1) +
      jetLength (vector n (minus q X S)) - tri (d+1))
    (hSpecialPlus : 0 < dimensions u n q (plus q Y T) (d+1) +
      jetLength (vector n (plus q Y T)) - tri (d+1)) :
    2*(best u n q d X ∅ + defect u n q d Y) +
        2*(∑ i : Even q, (q i.val).v.core.b) +
        (∑ i ∈ X, ((q i.val).v.core.h+1)) + inserted q Y + S.card + T.card =
      (2*dimensions u n q (minus q X S) (d+1) +
        jetLength (vector n (minus q X S)) - tri (d+1)) +
      (2*dimensions u n q (plus q Y T) (d+1) +
        jetLength (vector n (plus q Y T)) - tri (d+1)) ∧
    dimensions u n q (plus q Y T) (d+1) +
        jetLength (vector n (plus q Y T)) - tri (d+1) =
      defect u n q d Y + ∑ i ∈ T, ((q i.val).v.core.b+1) := by
  classical
  obtain ⟨hL₁,hL₂⟩ := actual_original_modified_length_identities n q X Y S T hHeights
  have hDef : defect u n q d Y = best u n q d ∅ Y +
      jetLength (totalWeight n q) - (tri (d+1) + inserted q Y) := rfl
  constructor
  · omega
  · have hFee : fee q T + (∑ i ∈ T, (q i.val).v.core.b) =
        ∑ i : Even q, (q i.val).v.core.b := by
      exact Finset.sum_sdiff (f := fun i : Even q => (q i.val).v.core.b) (Finset.subset_univ T)
    have hCard : (∑ i ∈ T, ((q i.val).v.core.b+1)) =
        (∑ i ∈ T, (q i.val).v.core.b) + T.card := by
      rw [Finset.sum_add_distrib]
      simp
    omega

end
end EPI.Quartet.Criteria
