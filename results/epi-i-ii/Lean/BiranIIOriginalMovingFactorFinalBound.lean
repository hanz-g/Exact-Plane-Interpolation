import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pure last inequality of the actual original Lemma 11.3 factor route.
The geometric data are not asserted here: r is the actual number of
distinct generic absolute factors in the same class B, H is actual
h⁰(M), b is actual h⁰(B), Q=M²=r²B² and K=-λ(M)=rK_B.
The actual Euler identity supplies the parity in the square-zero
case. The native coefficient-count and integral-member bound are
the other real inputs; this only finishes their arithmetic. -/
namespace BiranII.OriginalMovingFactorFinalBound
set_option autoImplicit false
noncomputable section

theorem original_moving_factor_final_bound
    (r b H : ℕ) (Bsq KB χB χO : ℤ)
    (hr : 0 < r) (hb : 0 < b)
    (hB : 0 ≤ Bsq) (hKB : 0 < KB)
    (hEuler : 2*χB = 2*χO+Bsq-KB)
    (hCount : H ≤ 1+r*(b-1))
    (hCliff : 2*(b : ℤ) ≤ Bsq+4)
    (Q K : ℝ)
    (hQ : Q = (r : ℝ)^2*(Bsq : ℝ))
    (hK : K = (r : ℝ)*(KB : ℝ)) :
    (H : ℝ) ≤ 1+max (Real.sqrt Q+Q/2) (K/2) := by
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hr)
  have hr₀ : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hb₁ : 1 ≤ b := Nat.succ_le_of_lt hb
  have hCountR₀ : (H : ℝ) ≤ ((1+r*(b-1) : ℕ) : ℝ) := by exact_mod_cast hCount
  have hCountR : (H : ℝ) ≤ 1+(r : ℝ)*((b : ℝ)-1) := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub hb₁] using hCountR₀
  have hCliffR : 2*(b : ℝ) ≤ (Bsq : ℝ)+4 := by exact_mod_cast hCliff
  have hBR : 0 ≤ (Bsq : ℝ) := by exact_mod_cast hB
  have hQ₀ : 0 ≤ Q := by rw [hQ]; exact mul_nonneg (sq_nonneg _) hBR
  by_cases hZero : Bsq = 0
  · have hZeroR : (Bsq : ℝ) = 0 := by exact_mod_cast hZero
    rw [hZeroR] at hCliffR
    have hbBound : (b : ℝ)-1 ≤ 1 := by linarith only [hCliffR]
    have hMul := mul_le_mul_of_nonneg_left hbBound hr₀
    have hKB₂ : 2 ≤ KB := by omega
    have hKB₂R : (2 : ℝ) ≤ (KB : ℝ) := by exact_mod_cast hKB₂
    have hKhalf : (r : ℝ) ≤ K/2 := by
      rw [hK]
      have hMulK := mul_le_mul_of_nonneg_left hKB₂R hr₀
      linarith only [hMulK]
    have hH : (H : ℝ) ≤ 1+K/2 := by linarith only [hCountR,hMul,hKhalf]
    have hMax : K/2 ≤ max (Real.sqrt Q+Q/2) (K/2) := le_max_right _ _
    linarith only [hH,hMax]
  · have hB₁ : 1 ≤ Bsq := by omega
    have hB₁R : (1 : ℝ) ≤ (Bsq : ℝ) := by exact_mod_cast hB₁
    have hRsq : (r : ℝ)^2 ≤ Q := by
      rw [hQ]
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hB₁R (sq_nonneg (r : ℝ)))
    have hRroot : (r : ℝ) ≤ Real.sqrt Q := by
      apply (sq_le_sq₀ hr₀ (Real.sqrt_nonneg Q)).mp
      rw [Real.sq_sqrt hQ₀]
      exact hRsq
    have hbBound : (b : ℝ)-1 ≤ 1+(Bsq : ℝ)/2 := by linarith only [hCliffR]
    have hMul := mul_le_mul_of_nonneg_left hbBound hr₀
    have hrSq' : (r : ℝ) ≤ (r : ℝ)^2 := by
      simpa only [one_mul,pow_two] using (mul_le_mul_of_nonneg_right hr₁ hr₀)
    have hrB : (r : ℝ)*(Bsq : ℝ) ≤ Q := by
      rw [hQ]
      exact mul_le_mul_of_nonneg_right hrSq' hBR
    have hH : (H : ℝ) ≤ 1+Real.sqrt Q+Q/2 := by
      nlinarith only [hCountR,hMul,hrB,hRroot]
    have hMax : Real.sqrt Q+Q/2 ≤ max (Real.sqrt Q+Q/2) (K/2) := le_max_left _ _
    linarith only [hH,hMax]
end
end BiranII.OriginalMovingFactorFinalBound
