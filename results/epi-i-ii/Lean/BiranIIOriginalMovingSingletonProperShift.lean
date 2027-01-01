import BiranIIOriginalMovingSignedShiftPerturbation
import BiranIIOriginalMovingSingletonPlaneRank

/-! Genuine ordinary singleton proper-order perturbation. The selected
label is literally a proper singleton i : I, not a near ray. All actual
other proper and signed near orders are unchanged. Admissible finite
offsets read back as the same original singleton order used by the
verified moving-point rank theorem. No clipped signed near weights. -/
namespace BiranII.OriginalMovingSingletonProperShift
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Asymptotic
open BiranII.OriginalSignedTransitionAdjointNorm
open BiranII.OriginalClusterMovingSignedTransitionEndpoints
open BiranII.OriginalMovingSingletonPlaneRank
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe w z
variable {I : Type w} {J : Type z}

def actualOriginalSignedProperOrderShift (i₀ : I) (δ : ℤ) (n : I → ℕ) (i : I) : ℕ := by
  classical
  exact if i=i₀ ∧ 0 ≤ (n i:ℤ)+δ then ((n i:ℤ)+δ).toNat else n i

private theorem moving_offset_abs (K : ℕ) (δ : Fin (2*K+1)) :
    |(actualOriginalMovingOffset K δ : ℝ)| ≤ (K:ℝ) := by
  have hNat : δ.val ≤ 2*K := by omega
  have hReal : (δ.val:ℝ) ≤ 2*(K:ℝ) := by exact_mod_cast hNat
  simp only [actualOriginalMovingOffset,Int.cast_sub,Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α:=ℝ) δ.val],by linarith only [hReal]⟩

private theorem actual_proper_order_shift_cast_abs (i₀ : I) (K : ℕ) (δ : Fin (2*K+1))
    (n : I → ℕ) (i : I) :
    |(actualOriginalSignedProperOrderShift i₀ (actualOriginalMovingOffset K δ) n i : ℝ)-
      (n i : ℝ)| ≤ (K:ℝ) := by
  classical
  let u := actualOriginalMovingOffset K δ
  by_cases h : i=i₀ ∧ 0 ≤ (n i:ℤ)+u
  · rw [show actualOriginalSignedProperOrderShift i₀ u n i = ((n i:ℤ)+u).toNat from
      ite_eq_left h]
    have hCast : (((n i:ℤ)+u).toNat:ℝ) = (n i:ℝ)+(u:ℝ) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg h.2,Int.cast_add,Int.cast_natCast]
    rw [hCast]
    have hx : (n i:ℝ)+(u:ℝ)-(n i:ℝ) = (u:ℝ) := by ring
    rw [hx]
    exact moving_offset_abs K δ
  · rw [show actualOriginalSignedProperOrderShift i₀ u n i=n i from ite_eq_right h,
        sub_self,abs_zero]
    positivity

theorem actual_original_moving_singleton_signed_shift_perturbation
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ)
    (chosen : I) (K : ℕ) (δ : Fin (2*K+1))
    (x : Input I J) (R c : ℝ)
    (hNear : ∀ i, |(actualSignedRetainedOrders n nV nH i : ℝ)-R*x i| ≤ c) :
    let n' := actualOriginalSignedProperOrderShift chosen (actualOriginalMovingOffset K δ) n
    ∀ i, |(actualSignedRetainedOrders n' nV nH i : ℝ)-R*x i| ≤ c+(K:ℝ) := by
  classical
  intro n' i
  have hDiff (i : Labels I J) :
      |(actualSignedRetainedOrders n' nV nH i : ℝ)-
        (actualSignedRetainedOrders n nV nH i : ℝ)| ≤ (K:ℝ) := by
    rcases i with i|⟨j,b⟩
    · change |((n' i:ℤ):ℝ)-((n i:ℤ):ℝ)| ≤ (K:ℝ)
      simp only [Int.cast_natCast]
      exact actual_proper_order_shift_cast_abs chosen K δ n i
    · refine Fin.cases ?_ (fun r => ?_) b
      · change |((nV j:ℤ):ℝ)-((nV j:ℤ):ℝ)| ≤ (K:ℝ)
        simp
      · change |(nH (j,r):ℝ)-(nH (j,r):ℝ)| ≤ (K:ℝ)
        simp
  let A : ℝ := actualSignedRetainedOrders n' nV nH i
  let B : ℝ := actualSignedRetainedOrders n nV nH i
  change |A-R*x i| ≤ c+(K:ℝ)
  calc
    _ = |(A-B)+(B-R*x i)| := congrArg abs (by ring)
    _ ≤ |A-B|+|B-R*x i| := abs_add_le _ _
    _ ≤ (K:ℝ)+c := add_le_add (hDiff i) (hNear i)
    _ = _ := add_comm _ _

theorem actual_original_moving_singleton_signed_offset_readback [Fintype I]
    (n : I → ℕ) (i₀ : I) (q K : ℕ)
    (hDist : |(q:ℝ)-(n i₀:ℝ)| ≤ (K:ℝ)) :
    ∃ δ : Fin (2*K+1),
      actualOriginalMovingOffset K δ = (q:ℤ)-(n i₀:ℤ) ∧
      actualOriginalSignedProperOrderShift i₀ (actualOriginalMovingOffset K δ) n =
        actualOriginalMovingSingletonOrder n i₀ q ∧
      ∀ x : I → ℝ,
        (∑ i, x i*(actualOriginalSignedProperOrderShift i₀ (actualOriginalMovingOffset K δ) n i : ℝ)) =
          (∑ i, x i*(n i:ℝ)) + x i₀*((q:ℝ)-(n i₀:ℝ)) := by
  classical
  have hD := abs_le.mp hDist
  have hL : -(K:ℤ) ≤ (q:ℤ)-(n i₀:ℤ) := by exact_mod_cast hD.1
  have hU : (q:ℤ)-(n i₀:ℤ) ≤ (K:ℤ) := by exact_mod_cast hD.2
  let z : ℤ := (q:ℤ)-(n i₀:ℤ)+(K:ℤ)
  have hz : 0 ≤ z := by dsimp [z]; omega
  have hzCast : (z.toNat:ℤ)=z := Int.toNat_of_nonneg hz
  have hzLen : z.toNat < 2*K+1 := by
    dsimp [z] at hzCast
    omega
  let δ : Fin (2*K+1) := ⟨z.toNat,hzLen⟩
  have hOff : actualOriginalMovingOffset K δ=(q:ℤ)-(n i₀:ℤ) := by
    change (z.toNat:ℤ)-(K:ℤ) = _
    rw [hzCast]
    dsimp [z]
    ring
  have hValid : 0 ≤ (n i₀:ℤ)+actualOriginalMovingOffset K δ := by
    rw [hOff]
    omega
  have hEq (i : I) :
      actualOriginalSignedProperOrderShift i₀ (actualOriginalMovingOffset K δ) n i =
        if i=i₀ then q else n i := by
    by_cases he : i=i₀
    · subst i
      rw [show actualOriginalSignedProperOrderShift i₀ (actualOriginalMovingOffset K δ) n i₀ =
        ((n i₀:ℤ)+actualOriginalMovingOffset K δ).toNat from ite_eq_left ⟨rfl,hValid⟩,
        ite_eq_left rfl,hOff]
      have h : (n i₀:ℤ)+((q:ℤ)-(n i₀:ℤ)) = (q:ℤ) := by ring
      rw [h,Int.toNat_natCast]
    · simp [actualOriginalSignedProperOrderShift,he]
  refine ⟨δ,hOff,funext hEq,?_⟩
  intro x
  calc
    _ = ∑ i : I, (x i*(n i:ℝ) +
        (if i=i₀ then x i₀*((q:ℝ)-(n i₀:ℝ)) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hEq i]
      by_cases he : i=i₀
      · subst i
        rw [ite_eq_left rfl,ite_eq_left rfl]
        ring
      · simp [he]
    _ = _ := by simp [Finset.sum_add_distrib]

end
end BiranII.OriginalMovingSingletonProperShift
