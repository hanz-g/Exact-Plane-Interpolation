import EPI.AsymptoticNef

/-! The signed upper transition endpoint in Paper II (11.2).  The canonical adjoint test in the native cohomology theorem first clips an order -1 to zero, then adds one to every retained order.  The clipping correction is bounded on a bounded perturbation of the same nonnegative isotropic vector.  This is the exact norm and coordinate input to that native upper endpoint; it is not a substitute nef class or a rank theorem. -/
namespace BiranII.OriginalSignedTransitionAdjointNorm
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria
open EPI.Quartet.Asymptotic
open scoped BigOperators
set_option autoImplicit false
noncomputable section

private theorem clipped_adjoint_bound {L : Type*} [Fintype L]
    (a : L → ℤ) (w : L → ℝ) (R C : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hw : ∀ i, 0 ≤ w i)
    (hunit : (∑ i, w i ^ 2) = 1)
    (ha : ∀ i, -1 ≤ a i) (hNear : ∀ i, |(a i : ℝ) - R*w i| ≤ C) :
    let z (i : L) : ℝ := (((a i).toNat + 1 : ℕ) : ℝ)
    (∀ i, |z i - R*w i| ≤ C+2) ∧
    (∑ i, z i ^ 2) ≤ 2*R*((∑ i, w i*(a i : ℝ))+(∑ i, w i)) - R^2 +
      (Fintype.card L : ℝ)*((C+2)^2+2*C) := by
  classical
  intro z
  have hPoint (i : L) :
      |z i - R*w i| ≤ C+2 ∧ R*w i*(z i-((a i : ℝ)+1)) ≤ C := by
    have hE := abs_le.mp (hNear i)
    have hW := mul_nonneg hR (hw i)
    by_cases h : 0 ≤ a i
    · have hZ : z i = (a i : ℝ)+1 := by
        change (((a i).toNat+1 : ℕ) : ℝ) = _
        rw [Nat.cast_add,Nat.cast_one,← Int.cast_natCast,Int.toNat_of_nonneg h]
      rw [hZ]
      refine ⟨abs_le.mpr ⟨by linarith [hE.1],by linarith [hE.2]⟩,?_⟩
      simpa only [sub_self,mul_zero] using hC
    · have hA : a i = -1 := by have hA' := ha i; omega
      have hZ : z i = 1 := by
        change (((a i).toNat+1 : ℕ) : ℝ) = 1
        rw [Int.toNat_of_nonpos (le_of_lt (lt_of_not_ge h))]
        norm_num
      rw [hA] at hE
      norm_num at hE
      rw [hZ,hA]
      constructor
      · exact abs_le.mpr ⟨by linarith [hE.1],by linarith⟩
      · norm_num
        linarith [hE.1]
  refine ⟨fun i => (hPoint i).1,?_⟩
  have hLocal (i : L) :
      z i ^ 2 ≤ 2*R*(w i*((a i : ℝ)+1)) - R^2*w i^2 + ((C+2)^2+2*C) := by
    have hAbs := (hPoint i).1
    have hS := pow_le_pow_left₀ (abs_nonneg (z i-R*w i)) hAbs 2
    rw [sq_abs] at hS
    calc
      _ = 2*R*(w i*((a i : ℝ)+1)) - R^2*w i^2 +
          2*(R*w i*(z i-((a i : ℝ)+1))) + (z i-R*w i)^2 := by ring
      _ ≤ _ := by linarith [(hPoint i).2,hS]
  have hSum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset L)) => hLocal i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,hunit,mul_one] at hSum
  simpa only [mul_add,mul_one,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] using hSum

variable {I J : Type*}

def actualSignedRetainedOrders (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ) :
    Labels I J → ℤ :=
  Sum.elim (fun i => (n i : ℤ))
    (fun r => Fin.cases (nV r.1 : ℤ) (fun j => nH (r.1,j)) r.2)

theorem actual_original_signed_shifted_vector
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ) :
    let orders (j : J) : Orders :=
      ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
    vector (above n) (shiftMarks orders (fun _ => true)) =
      (fun i => (actualSignedRetainedOrders n nV nH i).toNat + 1) := by
  intro orders
  funext i
  rcases i with i|⟨j,k⟩
  · simp [vector,above,actualSignedRetainedOrders]
  · refine Fin.cases ?_ (fun t => ?_) k
    · simp [vector,shiftMarks,orders,combine,tuple,actualSignedRetainedOrders]
    · simp only [actualSignedRetainedOrders,Sum.elim_inr,Fin.cases_succ]
      fin_cases t <;> simp [vector,shiftMarks,orders,combine,tuple]

theorem actual_original_signed_pair_readback [Fintype I] [Fintype J]
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ) (x : Input I J) :
    (∑ i, x i*(actualSignedRetainedOrders n nV nH i : ℝ)) =
      (∑ i : I ⊕ J, (Sum.elim (fun i => x (.inl i)) (fun j => x (.inr (j,0)))) i *
        ((Sum.elim n nV : I ⊕ J → ℕ) i : ℝ)) +
      ∑ r : J × Fin 3, x (.inr (r.1,r.2.succ))*(nH r : ℝ) := by
  classical
  let g (j : J) : ℝ := ∑ i : Fin 3, x (.inr (j,i.succ))*(nH (j,i) : ℝ)
  have hBlock (j : J) :
      (∑ i : Fin 4, x (.inr (j,i)) *
        (actualSignedRetainedOrders n nV nH (.inr (j,i)) : ℝ)) =
        x (.inr (j,0))*(nV j : ℝ) + g j := by
    rw [Fin.sum_univ_succ]
    simp only [actualSignedRetainedOrders,Sum.elim_inr,Fin.cases_zero,Fin.cases_succ,
      Int.cast_natCast,g]
  calc
    _ = (∑ i : I, x (.inl i)*(n i : ℝ)) +
        ∑ j : J, ∑ i : Fin 4, x (.inr (j,i)) *
          (actualSignedRetainedOrders n nV nH (.inr (j,i)) : ℝ) := by
      simp only [Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,actualSignedRetainedOrders,
        Sum.elim_inl,Sum.elim_inr,Int.cast_natCast]
    _ = (∑ i : I, x (.inl i)*(n i : ℝ)) +
        ((∑ j : J, x (.inr (j,0))*(nV j : ℝ)) + ∑ j, g j) := by
      simp_rw [hBlock,Finset.sum_add_distrib]
    _ = _ := by
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,g]
      rw [add_assoc]

theorem actual_original_signed_shifted_adjoint_estimate [Fintype I] [Fintype J]
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ)
    (x : Input I J) (R C : ℝ) (d : ℕ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hx : x ∈ slice (Labels I J))
    (hn : ∀ r, -1 ≤ nH r)
    (hNear : ∀ i, |(actualSignedRetainedOrders n nV nH i : ℝ)-R*x i| ≤ C) :
    let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
    let z := vector (above n) (shiftMarks w (fun _ => true))
    let s : ℝ := (d : ℝ) -
      (∑ i : I ⊕ J, (Sum.elim (fun i => x (.inl i)) (fun j => x (.inr (j,0)))) i *
        ((Sum.elim n nV : I ⊕ J → ℕ) i : ℝ)) -
      ∑ r : J × Fin 3, x (.inr (r.1,r.2.succ))*(nH r : ℝ)
    (∀ i, |(z i : ℝ)-R*x i| ≤ C+2) ∧
    ((normSq z : ℝ) ≤ ((d : ℝ)+3)^2 - 2*R*(s-kappa x) +
      (Fintype.card (Labels I J) : ℝ)*((C+2)^2+2*C)) := by
  classical
  intro w z s
  have hA (i : Labels I J) : -1 ≤ actualSignedRetainedOrders n nV nH i := by
    rcases i with i|⟨j,k⟩
    · simp [actualSignedRetainedOrders]
    · refine Fin.cases ?_ (fun i => ?_) k
      · simp [actualSignedRetainedOrders]
      · simpa only [actualSignedRetainedOrders,Sum.elim_inr,Fin.cases_succ] using hn (j,i)
  have h := clipped_adjoint_bound (actualSignedRetainedOrders n nV nH) x R C hR hC
    hx.2 hx.1 hA hNear
  have hZ : z = (fun i => (actualSignedRetainedOrders n nV nH i).toNat + 1) :=
    actual_original_signed_shifted_vector n nV nH
  have hNearZ : ∀ i, |(z i : ℝ)-R*x i| ≤ C+2 := by
    rw [hZ]
    exact h.1
  refine ⟨hNearZ,?_⟩
  have hNorm : (normSq z : ℝ) ≤
      2*R*((∑ i, x i*(actualSignedRetainedOrders n nV nH i : ℝ))+(∑ i, x i)) - R^2 +
       (Fintype.card (Labels I J) : ℝ)*((C+2)^2+2*C) := by
    rw [hZ]
    simpa only [normSq,Nat.cast_sum,Nat.cast_pow] using h.2
  rw [actual_original_signed_pair_readback n nV nH x] at hNorm
  unfold s kappa
  nlinarith [sq_nonneg ((d : ℝ)+3-R)]

end
end BiranII.OriginalSignedTransitionAdjointNorm
