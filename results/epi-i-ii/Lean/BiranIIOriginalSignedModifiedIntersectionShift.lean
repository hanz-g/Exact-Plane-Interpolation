import BiranIIOriginalSignedTransitionCriticalInputs

/-! Exact signed class displacement under the original modified
quartet orders. In particular, a negative near weight is not clipped
when computing the actual pairing in the two-special argument. -/
namespace BiranII.OriginalSignedModifiedIntersectionShift
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.Quartet.Asymptotic
open BiranII BiranII.OriginalClusterOrderAtSigned BiranII.OriginalSignedTransitionAdjointNorm
open scoped BigOperators
set_option autoImplicit false
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

theorem actual_original_signed_modified_intersection_shift
    (n : I → ℕ) (o : J → Cluster K)
    (A B : Finset (Odd o)) (T : Finset (Even o)) (hAB : Disjoint A B)
    (x : Input I J) :
    let δ (j : J) : ℤ := by
      classical
      exact if lowers o B j then -1 else if raises o A T j then 1 else 0
    let nV (j : J) : ℕ := (((o j).v.l : ℤ)+δ j).toNat
    let nH (b : J × Fin 3) : ℤ :=
      (![ ((o b.1).v.p : ℤ),((o b.1).v.q : ℤ),((o b.1).v.r : ℤ)] : Fin 3 → ℤ) b.2 - δ b.1
    let a := actualSignedRetainedOrders n nV nH
    let base := vector n (plain o)
    (∑ i, x i*(a i : ℝ))-(∑ i, x i*(base i : ℝ)) =
      ∑ j, excess x j*(δ j : ℝ) := by
  classical
  intro δ nV nH a base
  have hV (j : J) : (nV j : ℝ) = ((o j).v.l : ℝ)+(δ j : ℝ) := by
    have hN : 0 ≤ ((o j).v.l : ℤ)+δ j :=
      (actual_original_orderAt_signed_clipping o A B T hAB j).2.1
    have hCast : (nV j : ℤ) = ((o j).v.l : ℤ)+δ j := Int.toNat_of_nonneg hN
    exact_mod_cast hCast
  have hOrd : (∑ i : I, (x (.inl i)*(a (.inl i) : ℝ)-
      x (.inl i)*(base (.inl i) : ℝ))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change x (.inl i)*(n i : ℝ)-x (.inl i)*(n i : ℝ) = 0
    exact sub_self _
  have hBlock (j : J) :
      (∑ i : Fin 4, (x (.inr (j,i))*(a (.inr (j,i)) : ℝ)-
        x (.inr (j,i))*(base (.inr (j,i)) : ℝ))) =
      excess x j*(δ j : ℝ) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    change
      (x (.inr (j,0))*(nV j : ℝ)-x (.inr (j,0))*((o j).v.l : ℝ)) +
      ((x (.inr (j,1))*((((o j).v.p : ℤ)-δ j : ℤ) : ℝ)-
        x (.inr (j,1))*((o j).v.p : ℝ)) +
      ((x (.inr (j,2))*((((o j).v.q : ℤ)-δ j : ℤ) : ℝ)-
        x (.inr (j,2))*((o j).v.q : ℝ)) +
       (x (.inr (j,3))*((((o j).v.r : ℤ)-δ j : ℤ) : ℝ)-
        x (.inr (j,3))*((o j).v.r : ℝ)))) = _
    rw [hV j]
    push_cast
    unfold excess spread
    ring
  rw [← Finset.sum_sub_distrib]
  simp only [Labels,Fintype.sum_sum_type,Fintype.sum_prod_type]
  rw [hOrd,zero_add]
  exact Finset.sum_congr rfl fun j _ => hBlock j

end
end BiranII.OriginalSignedModifiedIntersectionShift
