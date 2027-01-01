import BiranIIOriginalSignedTransitionAdjointNorm

/-! Exact genuine bounded signed near-order perturbation, extracted from
the original all-offset native transition theorem to isolate arithmetic
from its heavy original surface class. Same definitions and public
theorem in the original namespace. -/
namespace BiranII.OriginalClusterMovingSignedTransitionEndpoints
open EPI.Quartet EPI.Quartet.Cluster
open BiranII.OriginalSignedTransitionAdjointNorm EPI.Quartet.Asymptotic
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe w z
variable {I : Type w} {J : Type z}

def actualOriginalSignedNearOrderShift (c : J × Fin 3) (δ : ℤ)
    (nH : J × Fin 3 → ℤ) (b : J × Fin 3) : ℤ := by
  classical
  exact if b=c ∧ -1 ≤ nH b+δ then nH b+δ else nH b

def actualOriginalMovingOffset (K : ℕ) (δ : Fin (2*K+1)) : ℤ := (δ.val : ℤ)-(K : ℤ)

private theorem moving_offset_abs (K : ℕ) (δ : Fin (2*K+1)) :
    |(actualOriginalMovingOffset K δ : ℝ)| ≤ (K : ℝ) := by
  have hNat : δ.val ≤ 2*K := by omega
  have hReal : (δ.val:ℝ) ≤ 2*(K:ℝ) := by exact_mod_cast hNat
  simp only [actualOriginalMovingOffset,Int.cast_sub,Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α:=ℝ) δ.val],by linarith only [hReal]⟩

theorem shifted_near_order_ge (c : J × Fin 3) (δ : ℤ)
    (nH : J × Fin 3 → ℤ) (hn : ∀ b, -1 ≤ nH b) (b : J × Fin 3) :
    -1 ≤ actualOriginalSignedNearOrderShift c δ nH b := by
  classical
  by_cases h : b=c ∧ -1 ≤ nH b+δ
  · rw [show actualOriginalSignedNearOrderShift c δ nH b=nH b+δ from ite_eq_left h]
    exact h.2
  · rw [show actualOriginalSignedNearOrderShift c δ nH b=nH b from ite_eq_right h]
    exact hn b

private theorem shifted_near_order_abs (c : J × Fin 3) (K : ℕ) (δ : Fin (2*K+1))
    (nH : J × Fin 3 → ℤ) (b : J × Fin 3) :
    |(actualOriginalSignedNearOrderShift c (actualOriginalMovingOffset K δ) nH b : ℝ)-
      (nH b:ℝ)| ≤ (K:ℝ) := by
  classical
  let u := actualOriginalMovingOffset K δ
  by_cases he : b=c ∧ -1 ≤ nH b+u
  · rw [show actualOriginalSignedNearOrderShift c u nH b=nH b+u from ite_eq_left he,Int.cast_add]
    have hx : (nH b:ℝ)+(u:ℝ)-(nH b:ℝ) = (u:ℝ) := by ring
    rw [hx]
    exact moving_offset_abs K δ
  · rw [show actualOriginalSignedNearOrderShift c u nH b=nH b from ite_eq_right he,sub_self,abs_zero]
    positivity

theorem actual_original_moving_signed_shift_perturbation
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ)
    (chosen : J × Fin 3) (K : ℕ) (δ : Fin (2*K+1))
    (x : Input I J) (R c : ℝ)
    (hNear : ∀ i, |(actualSignedRetainedOrders n nV nH i : ℝ)-R*x i| ≤ c) :
    let nH' := actualOriginalSignedNearOrderShift chosen (actualOriginalMovingOffset K δ) nH
    ∀ i, |(actualSignedRetainedOrders n nV nH' i : ℝ)-R*x i| ≤ c+(K:ℝ) := by
  classical
  intro nH' i
  have hDiff (i : Labels I J) :
      |(actualSignedRetainedOrders n nV nH' i : ℝ)-
        (actualSignedRetainedOrders n nV nH i : ℝ)| ≤ (K:ℝ) := by
    rcases i with i|⟨j,b⟩
    · change |((n i:ℤ):ℝ)-((n i:ℤ):ℝ)| ≤ (K:ℝ)
      simp
    · refine Fin.cases ?_ (fun r => ?_) b
      · change |((nV j:ℤ):ℝ)-((nV j:ℤ):ℝ)| ≤ (K:ℝ)
        simp
      · change |(nH' (j,r):ℝ)-(nH (j,r):ℝ)| ≤ (K:ℝ)
        exact shifted_near_order_abs chosen K δ nH (j,r)
  let A : ℝ := actualSignedRetainedOrders n nV nH' i
  let B : ℝ := actualSignedRetainedOrders n nV nH i
  change |A-R*x i| ≤ c+(K:ℝ)
  calc
    _ = |(A-B)+(B-R*x i)| := congrArg abs (by ring)
    _ ≤ |A-B|+|B-R*x i| := abs_add_le _ _
    _ ≤ (K:ℝ)+c := add_le_add (hDiff i) (hNear i)
    _ = _ := add_comm _ _

end
end BiranII.OriginalClusterMovingSignedTransitionEndpoints
