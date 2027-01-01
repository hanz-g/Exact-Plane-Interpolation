import BiranIIOriginalSignedTransitionAdjointNorm

/-! Exact signed Euler expansion and uniform error from the actual
original full retained line row.  No asymptotic notation or replacement
of the signed order -1 by a different Picard class is used.  The
unclipped signed coordinate vector is the one already read back in
the original native real intersection. -/
namespace BiranII.OriginalSignedTransitionEulerBound
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria
open EPI.Quartet.Asymptotic
open BiranII.OriginalSignedTransitionAdjointNorm
open scoped BigOperators
set_option autoImplicit false
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

private theorem actual_signed_euler_cost
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ) :
    let a := actualSignedRetainedOrders n nV nH
    (∑ i, (a i : ℝ)*((a i : ℝ)+1)) =
      (∑ i : I ⊕ J, ((Sum.elim n nV : I ⊕ J → ℕ) i : ℝ) *
        (((Sum.elim n nV : I ⊕ J → ℕ) i : ℝ)+1)) +
      ∑ r : J × Fin 3, (nH r : ℝ)*((nH r : ℝ)+1) := by
  classical
  intro a
  have hP : (∑ i, ((a i : ℝ)+1)*(a i : ℝ)) =
      (∑ i : I ⊕ J, (Sum.elim (fun i => (n i : ℝ)+1) (fun j => (nV j : ℝ)+1)) i *
        ((Sum.elim n nV : I ⊕ J → ℕ) i : ℝ)) +
      ∑ r : J × Fin 3, ((nH r : ℝ)+1)*(nH r : ℝ) := by
    simpa only [a,actualSignedRetainedOrders,Sum.elim_inl,Sum.elim_inr,
      Fin.cases_zero,Fin.cases_succ,Int.cast_natCast] using
      actual_original_signed_pair_readback n nV nH (fun i => (a i : ℝ)+1)
  calc
    _ = (∑ i, ((a i : ℝ)+1)*(a i : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    _ = _ := hP
    _ = _ := by
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_comm]

theorem actual_original_signed_transition_euler_expansion
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ)
    (x : Input I J) (R : ℝ) (d : ℕ) (χ : ℤ)
    (hx : countSq x = 1)
    (hχ : 2*χ = 2*((d+2).choose 2 : ℤ) -
      (∑ i : I ⊕ J, ((Sum.elim n nV : I ⊕ J → ℕ) i : ℤ) *
        (((Sum.elim n nV : I ⊕ J → ℕ) i : ℤ)+1)) -
      ∑ r : J × Fin 3, nH r*(nH r+1)) :
    let a := actualSignedRetainedOrders n nV nH
    2*(χ : ℝ)-2*R*((d : ℝ)-(∑ i, x i*(a i : ℝ))-kappa x/2) =
      ((d : ℝ)-R)^2 - (∑ i, ((a i : ℝ)-R*x i)^2) +
        3*((d : ℝ)-R)+2 - ∑ i, ((a i : ℝ)-R*x i) := by
  classical
  intro a
  have hUnit : (∑ i, x i^2) = 1 := hx
  have hBinNat : 2*(d+2).choose 2 = (d+2)*(d+1) :=
    (Nat.two_mul_choose_two (d+2)).trans
      (congrArg (fun z : ℕ => (d+2)*z) (by omega))
  have hBin : 2*((d+2).choose 2 : ℝ) = ((d : ℝ)+2)*((d : ℝ)+1) := by
    exact_mod_cast hBinNat
  have hC := actual_signed_euler_cost n nV nH
  have hχR := congrArg (fun z : ℤ => (z : ℝ)) hχ
  push_cast at hχR
  rw [hBin] at hχR
  have hCost : (∑ i, (a i : ℝ)*((a i : ℝ)+1)) =
      (∑ i, (a i : ℝ)^2) + ∑ i, (a i : ℝ) := by
    calc
      _ = ∑ i, ((a i : ℝ)^2+(a i : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := Finset.sum_add_distrib
  have hχP : 2*(χ : ℝ) = ((d : ℝ)+2)*((d : ℝ)+1) -
      (∑ i, (a i : ℝ)^2) - ∑ i, (a i : ℝ) := by
    change (∑ i, (a i : ℝ)*((a i : ℝ)+1)) =
      (∑ i : I ⊕ J, ((Sum.elim n nV : I ⊕ J → ℕ) i : ℝ) *
        (((Sum.elim n nV : I ⊕ J → ℕ) i : ℝ)+1)) +
      ∑ r : J × Fin 3, (nH r : ℝ)*((nH r : ℝ)+1) at hC
    nlinarith only [hχR,hC,hCost]
  have hSquare : (∑ i, ((a i : ℝ)-R*x i)^2) =
      (∑ i, (a i : ℝ)^2) - 2*R*(∑ i, x i*(a i : ℝ)) + R^2 := by
    calc
      _ = ∑ i, ((a i : ℝ)^2-2*R*(x i*(a i : ℝ))+R^2*x i^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          ← Finset.mul_sum,hUnit,mul_one]
  have hLinear : (∑ i, ((a i : ℝ)-R*x i)) =
      (∑ i, (a i : ℝ))-R*(∑ i, x i) := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [hSquare,hLinear]
  unfold kappa
  nlinarith only [hχP]

theorem actual_original_signed_transition_euler_error
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ)
    (x : Input I J) (R A c : ℝ) (d : ℕ) (χ : ℤ)
    (hx : countSq x = 1)
    (hχ : 2*χ = 2*((d+2).choose 2 : ℤ) -
      (∑ i : I ⊕ J, ((Sum.elim n nV : I ⊕ J → ℕ) i : ℤ) *
        (((Sum.elim n nV : I ⊕ J → ℕ) i : ℤ)+1)) -
      ∑ r : J × Fin 3, nH r*(nH r+1))
    (hDegree : |(d : ℝ)-R| ≤ A)
    (hNear : ∀ i, |(actualSignedRetainedOrders n nV nH i : ℝ)-R*x i| ≤ c) :
    let a := actualSignedRetainedOrders n nV nH
    |2*(χ : ℝ)-2*R*((d : ℝ)-(∑ i, x i*(a i : ℝ))-kappa x/2)| ≤
      A^2+(Fintype.card (Labels I J) : ℝ)*c^2+3*A+2+
        (Fintype.card (Labels I J) : ℝ)*c := by
  classical
  intro a
  let v (i : Labels I J) := (a i : ℝ)-R*x i
  let N : ℝ := Fintype.card (Labels I J)
  rw [actual_original_signed_transition_euler_expansion n nV nH x R d χ hx hχ]
  change |((d : ℝ)-R)^2-(∑ i, v i^2)+3*((d : ℝ)-R)+2-∑ i, v i| ≤
    A^2+N*c^2+3*A+2+N*c
  have hD := abs_le.mp hDegree
  have hDS := pow_le_pow_left₀ (abs_nonneg ((d : ℝ)-R)) hDegree 2
  rw [sq_abs] at hDS
  have hSq₀ : 0 ≤ ∑ i, v i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have hSq₁ : (∑ i, v i^2) ≤ N*c^2 := by
    calc
      _ ≤ ∑ _i : Labels I J, c^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hS := pow_le_pow_left₀ (abs_nonneg (v i)) (hNear i) 2
        simpa only [sq_abs] using hS
      _ = _ := by simp [N,nsmul_eq_mul]
  have hLin₀ : -(N*c) ≤ ∑ i, v i := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Labels I J))) =>
      (abs_le.mp (hNear i)).1)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_neg] using h
  have hLin₁ : (∑ i, v i) ≤ N*c := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Labels I J))) =>
      (abs_le.mp (hNear i)).2)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N] using h
  apply abs_le.mpr
  constructor
  · nlinarith only [hD.1,hSq₁,hLin₁,sq_nonneg ((d : ℝ)-R),sq_nonneg A,
      mul_nonneg (show 0 ≤ N by positivity) (sq_nonneg c)]
  · nlinarith only [hD.2,hDS,hSq₀,hLin₀,
      mul_nonneg (show 0 ≤ N by positivity) (sq_nonneg c)]

theorem actual_original_signed_transition_input_bound
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ)
    (x : Input I J) (R c : ℝ) (hc : 0 ≤ c)
    (hx : x ∈ slice (Labels I J))
    (hNear : ∀ i, |(actualSignedRetainedOrders n nV nH i : ℝ)-R*x i| ≤ c) :
    let a := actualSignedRetainedOrders n nV nH
    |(∑ i, x i*(a i : ℝ))-R| ≤ (Fintype.card (Labels I J) : ℝ)*c ∧
    kappa x ≤ (Fintype.card (Labels I J) : ℝ) := by
  classical
  intro a
  let N : ℝ := Fintype.card (Labels I J)
  have hUnit : (∑ i, x i^2) = 1 := hx.1
  have hX (i : Labels I J) : x i ≤ 1 := by
    have hS : x i^2 ≤ ∑ j, x j^2 :=
      Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Labels I J))) =>
        sq_nonneg (x j)) (Finset.mem_univ i)
    rw [hUnit] at hS
    exact le_of_sq_le_sq (by simpa only [one_pow] using hS) zero_le_one
  have hE (i : Labels I J) :
      -c ≤ x i*((a i : ℝ)-R*x i) ∧ x i*((a i : ℝ)-R*x i) ≤ c := by
    have hE := abs_le.mp (hNear i)
    have hL := mul_le_mul_of_nonneg_left hE.1 (hx.2 i)
    have hH := mul_le_mul_of_nonneg_left hE.2 (hx.2 i)
    have hB := mul_le_mul_of_nonneg_right (hX i) hc
    exact ⟨by nlinarith only [hL,hB],by nlinarith only [hH,hB]⟩
  have hSum : (∑ i, x i*((a i : ℝ)-R*x i)) =
      (∑ i, x i*(a i : ℝ))-R := by
    calc
      _ = ∑ i, (x i*(a i : ℝ)-R*x i^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,hUnit,mul_one]
  have hLow : -(N*c) ≤ ∑ i, x i*((a i : ℝ)-R*x i) := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Labels I J))) =>
      (hE i).1)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_neg] using h
  have hHigh : (∑ i, x i*((a i : ℝ)-R*x i)) ≤ N*c := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Labels I J))) =>
      (hE i).2)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N] using h
  rw [hSum] at hLow hHigh
  refine ⟨abs_le.mpr ⟨hLow,hHigh⟩,?_⟩
  have hZ : (∑ i, x i) ≤ N := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Labels I J))) => hX i)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,N] using h
  unfold kappa
  linarith only [hZ]

end
end BiranII.OriginalSignedTransitionEulerBound
