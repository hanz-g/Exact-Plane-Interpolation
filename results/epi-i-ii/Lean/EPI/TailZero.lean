import EPI.TailAdjoint

/-! A uniform slow degree-zero allowance via the index. This works even for κ > 1 and needs no ray-exclusion test. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b : ℤ}

theorem Data.center_eq (h : Data d m a b) : center d m * scale m = χ d m := by
  exact div_mul_cancel₀ _ (show scale m ≠ 0 by linarith only [h.scale_pos])

theorem Data.zero_charge (h : Data d m a b) (t : s d m a b = 3) :
    (κ d m a b - 1)*κ d m a b ≤ 1056 ∧
    (m < 200000 → (κ d m a b - 1)*κ d m a b ≤ 380) := by
  have f := h.round_bound
  unfold EPI.Tail.t width bound at f
  rw [t] at f
  push_cast at f
  have r : (-18:ℝ) < κ d m a b := by linarith only [f.1]
  have v : -18 < κ d m a b := by exact_mod_cast r
  have g : -17 ≤ κ d m a b := by omega
  split at f
  · have p : (κ d m a b:ℝ)<21 := by linarith only [f.2]
    have q : κ d m a b < 21 := by exact_mod_cast p
    have w : κ d m a b ≤ 20 := by omega
    have u : (κ d m a b - 1)*κ d m a b ≤ 380 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr w),g]
    exact ⟨by omega,fun _ => u⟩
  next j =>
    have p : (κ d m a b:ℝ)<34 := by linarith only [f.2]
    have q : κ d m a b < 34 := by exact_mod_cast p
    have w : κ d m a b ≤ 33 := by omega
    refine ⟨?_,fun e => (j e).elim⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr w),g]

theorem Data.zero_allowance (h : Data d m a b) (t : s d m a b = 3) :
    1 + ell d m a / 6 ≤ δ d m a b - ts d m a b := by
  have c := h.choice.inside.1
  rw [t] at c
  push_cast at c
  have u : (χ d m:ℝ) ≤ -0.54*scale m := by
    rw [← h.center_eq]
    exact mul_le_mul_of_nonneg_right (by linarith only [c]) (by linarith only [h.scale_pos])
  have w := slow_target d m a b
  rw [t, index,show (3:ℤ)-3 = 0 by rfl,mul_zero,sub_add_cancel] at w
  have i := h.zero_charge t
  by_cases j : m < 200000
  · have y : (ell d m a:ℝ)+6*(χ d m:ℝ)+1140 < 0 := by linarith only [h.base.2,u,h.scale_pos]
    have z : ell d m a+6*χ d m+1140 < 0 := by exact_mod_cast y
    have := i.2 j
    omega
  · have y : (ell d m a:ℝ)+6*(χ d m:ℝ)+3168 < 0 := by linarith only [h.base.2,u,h.scale_long j]
    have z : ell d m a+6*χ d m+3168 < 0 := by exact_mod_cast y
    omega

end
end EPI.Tail
