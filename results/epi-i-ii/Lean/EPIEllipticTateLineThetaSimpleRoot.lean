import EPIEllipticTateLineNormalizedDerivative

/-! Only the index one term has norm one after taking the logarithmic derivative. In particular this remains true when the norm of 2 is smaller than 1. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries

variable [CharZero K] {s : ℤ}

open Finset


omit [CharZero K] [CompleteSpace K] in
theorem tangent_estimate (hq : ‖(q : K)‖ < 1) (j : ℤ) (hj : j ≠ 1) :
    ‖tangentTerm q j‖ ≤ ‖(q : K)‖ := by
  by_cases h : j = 0
  · simpa only [h,tangentTerm,Int.cast_zero,zero_mul,norm_zero] using norm_nonneg (q : K)
  rw [tangentTerm,norm_mul]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K j)) ?_
  have he : 1 ≤ j*(j-1)/2 := by
    suffices 2 ≤ j*(j-1) by omega
    rcases lt_or_gt_of_ne h with hh|hh
    · nlinarith
    · have : 2 ≤ j := by omega
      nlinarith
  simp only [tateThetaCoeff,norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul]
  simpa only [zpow_one] using
    (zpow_right_strictAnti₀ (norm_pos_iff.mpr q.ne_zero) hq).antitone he

theorem tangent_nonzero (hq : ‖(q : K)‖ < 1) (p : Kˣ) {s : ℤ} (hs : s ≠ 0) :
    coeff 1 (taylor s p (single q (-p⁻¹)).val) ≠ 0 := by
  rw [tangent_multiple hq p]
  refine mul_ne_zero (Int.cast_ne_zero.mpr hs) ?_
  refine survives (tangent_sum hq p) (norm_nonneg _) hq ?_ (tangent_estimate hq)
  simp [tangentTerm,tateThetaCoeff]

end
end EPI.Elliptic.TateLine
