import EPI.TailWindow

/-! Both columns of (12.8) follow from the ideal target, the strict window, and the eight-interval bound. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b j : ℤ} {z : ℝ}
variable {L : ℝ}

def lower (d m a b : ℤ) (L : ℝ) : ℝ :=
  if (δ d m a b:ℝ) < 4*L then 2.27 else 2.59

def upper (d m a b : ℤ) (L : ℝ) : ℝ :=
  if (δ d m a b:ℝ) < 4*L then 3.19 else 3.52

theorem errors (h : Speed d m a b L z) (t : 5400 < b) :
    |τ a b * discrepancy b.toNat z| ≤ 2.402 * 0.035 ∧
    0 ≤ σ a b z * (1+1/τ a b)/2 ∧
    σ a b z * (1+1/τ a b)/2 ≤ 0.060 * (1 + 1/2.381)/2 := by
  have v := eight_intervals (n:=b.toNat) (by omega) h.range.1.le h.range.2.le
  have u := h.ratio
  have w := h.gap
  have r : 0 < τ a b := by linarith
  have s : 0 < σ a b z := by linarith
  refine ⟨?_,by positivity,?_⟩
  · rw [abs_mul,abs_of_pos r]
    exact mul_le_mul u.2.le v (abs_nonneg _) (by norm_num)
  · apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ)≤2)
    exact mul_le_mul w.2.le
      (add_le_add le_rfl (one_div_le_one_div_of_le (by norm_num) u.1.le)) (by positivity)
        (by norm_num)

set_option maxHeartbeats 500000 in
theorem fast_bounds (g : Size d m a b L) (h : Speed d m a b L z) :
    lower d m a b L * L < (fast d m a (floorSum b z):ℝ) ∧
      (fast d m a (floorSum b z):ℝ) < upper d m a b L * L := by
  have i := g.fastPow
  have j := g.slowPow
  have ap : 0 < a := by omega
  have t : (0:ℝ)<a := by exact_mod_cast ap
  have e := fast_identity d m ap (by omega : 0 < b) z
  have d0 := h.loss
  obtain ⟨v,s,r⟩ := errors h j
  rw [abs_le] at v
  have y : 1.5 - target d m a b L - 0.060 * (1 + 1/2.381)/2 - 2.402 * 0.035 <
      (fast d m a (floorSum b z):ℝ) / a ∧
      (fast d m a (floorSum b z):ℝ) / a <
      1.5 - target d m a b L + 0.00000001 + 2.402 * 0.035 := by
    constructor <;> linarith
  rw [lt_div_iff₀ t,div_lt_iff₀ t] at y
  have f := g.fastRange
  have p := g.scale
  unfold target at y
  unfold lower upper
  split <;> simp_all only [↓reduceIte] <;> constructor <;> linarith

end
end EPI.Tail
