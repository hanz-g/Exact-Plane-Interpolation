import EPI.TailFast

/-! The sufficient numerical tests (11.2), the common window (11.3) and the tighter bounds (12.6). -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b j : ℤ} {z : ℝ}

def target (d m a b : ℤ) (L : ℝ) : ℝ :=
  if (δ d m a b:ℝ) < 4*L then 0.838 else 0.762

theorem target_bounds (d m a b : ℤ) (L : ℝ) :
    0.762 ≤ target d m a b L ∧ target d m a b L ≤ 0.838 := by
  unfold target
  split <;> norm_num

structure Speed (d m a b : ℤ) (L z : ℝ) : Prop where
  ratio : 2.381 < τ a b ∧ τ a b < 2.402
  gap : 0.020 < σ a b z ∧ σ a b z < 0.060
  range : 0.4063 < z ∧ z < 0.41624
  loss : target d m a b L - 0.00000001 < Δ d m a b z ∧ Δ d m a b z < target d m a b L

structure Window (d m a b : ℤ) (z : ℝ) : Prop where
  ratio : 2.370 ≤ τ a b ∧ τ a b ≤ 2.412
  gap : 0.01 ≤ σ a b z ∧ σ a b z ≤ 1/15
  sum : τ a b + σ a b z ≤ 2.472
  loss : 0.761 ≤ Δ d m a b z ∧ Δ d m a b z ≤ 0.84

structure Size (d m a b : ℤ) (L : ℝ) : Prop where
  scale : 539 < L
  fastPow : 2290 < a
  slowPow : 5400 < b
  fastRange : 4.252*L < a ∧ (a:ℝ) < 4.272*L
  slowRange : 10*L < b ∧ (b:ℝ) < 10.3*L
  total : 3.20*L < δ d m a b ∧ (δ d m a b:ℝ) < 5.545*L
  slowDegree : 2.964*L < ts d m a b ∧ (ts d m a b:ℝ) < 3.036*L
  fastDegree : 12*L < tf d m a b

structure Sufficient (d m a b j : ℤ) : Prop where
  fastDeg : a+3 ≤ tf d m a b
  slowDeg : 0 < ts d m a b
  fastDef : 0 ≤ fast d m a j ∧ fast d m a j ≤ a
  slowDef : 0 ≤ 2*slow d m a b j ∧ 2*slow d m a b j < b
  remaining : 0 ≤ 2*(ts d m a b-slow d m a b j) ∧ 2*(ts d m a b-slow d m a b j) < b+1

variable {L : ℝ}

theorem Speed.window (h : Speed d m a b L z) : Window d m a b z := by
  have u := target_bounds d m a b L
  obtain ⟨⟨r,t⟩,⟨s,l⟩,_,⟨i,g⟩⟩ := h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,⟨?_,?_⟩⟩ <;> linarith

theorem Speed.admissible (h : Speed d m a b L z) (p : 2290 < a) :
    1/3 < z ∧ z < 1/2 ∧ (a:ℝ)/2 < z*b ∧ z*b < (a:ℝ)-1 := by
  have hp : (2290:ℝ) < a := by exact_mod_cast p
  have t : 2.381*(a:ℝ) < b ∧ (b:ℝ) < 2.402*a :=
    ⟨(lt_div_iff₀ (by linarith : (0:ℝ)<a)).mp h.ratio.1,
      (div_lt_iff₀ (by linarith : (0:ℝ)<a)).mp h.ratio.2⟩
  have r := h.range
  refine ⟨by linarith,by linarith,?_,?_⟩
  · nlinarith [mul_pos (sub_pos.mpr r.1) (show (0:ℝ)<b by linarith)]
  · have e : τ a b *(a:ℝ) = b := div_mul_cancel₀ _ (by linarith : (a:ℝ) ≠ 0)
    have s : (a:ℝ)*σ a b z = τ a b*((a:ℝ)-z*b) := by
      unfold σ mass
      rw [← e]
      ring
    apply lt_sub_iff_add_lt.mpr
    have g := h.ratio
    have j := mul_lt_mul_of_pos_left h.gap.1 (show (0:ℝ)<a by linarith)
    apply (mul_lt_mul_iff_right₀ (show 0 < τ a b by linarith)).mp
    linarith

end
end EPI.Tail
