import BiranIIOriginalMovingSignedShiftPerturbation

/-! The exact bounded integer offset is read back as the specified new
nonnegative order on the SAME selected marked label. Every other genuine
signed order stays identical, including −1. The real intersection-weight
pair changes by precisely the actual selected coefficient times the
integer offset. No clipping of signed sums. -/
namespace BiranII.OriginalMovingSignedOffsetReadback
open BiranII.OriginalClusterMovingSignedTransitionEndpoints
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe z
variable {J : Type z} [Fintype J]

theorem actual_original_moving_signed_offset_readback
    (nH : J × Fin 3 → ℤ) (b₀ : J × Fin 3) (m q K : ℕ)
    (hm : (m : ℤ) = nH b₀)
    (hDist : |(q:ℝ)-(m:ℝ)| ≤ (K:ℝ)) :
    let _ : DecidableEq J := Classical.decEq J
    ∃ δ : Fin (2*K+1),
      actualOriginalMovingOffset K δ = (q:ℤ)-(m:ℤ) ∧
      (∀ b : J × Fin 3, actualOriginalSignedNearOrderShift b₀ (actualOriginalMovingOffset K δ) nH b =
        if b=b₀ then (q:ℤ) else nH b) ∧
      ∀ x : J × Fin 3 → ℝ,
        (∑ b, x b*(actualOriginalSignedNearOrderShift b₀ (actualOriginalMovingOffset K δ) nH b : ℝ)) =
          (∑ b, x b*(nH b:ℝ)) + x b₀*((q:ℝ)-(m:ℝ)) := by
  classical
  intro dec
  let _ : DecidableEq J := dec
  have hD := abs_le.mp hDist
  have hL : -(K:ℤ) ≤ (q:ℤ)-(m:ℤ) := by exact_mod_cast hD.1
  have hU : (q:ℤ)-(m:ℤ) ≤ (K:ℤ) := by exact_mod_cast hD.2
  let z : ℤ := (q:ℤ)-(m:ℤ)+(K:ℤ)
  have hz : 0 ≤ z := by dsimp [z]; omega
  have hzCast : (z.toNat:ℤ)=z := Int.toNat_of_nonneg hz
  have hzLen : z.toNat < 2*K+1 := by
    dsimp [z] at hzCast
    omega
  let δ : Fin (2*K+1) := ⟨z.toNat,hzLen⟩
  have hOff : actualOriginalMovingOffset K δ=(q:ℤ)-(m:ℤ) := by
    change (z.toNat:ℤ)-(K:ℤ) = _
    rw [hzCast]
    dsimp [z]
    ring
  have hValid : -1 ≤ nH b₀+actualOriginalMovingOffset K δ := by
    rw [hOff,← hm]
    omega
  have hEq (b : J × Fin 3) :
      actualOriginalSignedNearOrderShift b₀ (actualOriginalMovingOffset K δ) nH b =
        if b=b₀ then (q:ℤ) else nH b := by
    by_cases he : b=b₀
    · subst b
      rw [show actualOriginalSignedNearOrderShift b₀ (actualOriginalMovingOffset K δ) nH b₀ =
        nH b₀+actualOriginalMovingOffset K δ from ite_eq_left ⟨rfl,hValid⟩,
        ite_eq_left rfl,hOff,← hm]
      ring
    · simp [actualOriginalSignedNearOrderShift,he]
  refine ⟨δ,hOff,hEq,?_⟩
  intro x
  calc
    _ = ∑ b : J × Fin 3, (x b*(nH b:ℝ) +
        (if b=b₀ then x b₀*((q:ℝ)-(m:ℝ)) else 0)) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [hEq b]
      by_cases he : b=b₀
      · subst b
        rw [ite_eq_left rfl,ite_eq_left rfl,Int.cast_natCast,← hm,Int.cast_natCast]
        ring
      · simp [he]
    _ = _ := by simp [Finset.sum_add_distrib]

end
end BiranII.OriginalMovingSignedOffsetReadback
