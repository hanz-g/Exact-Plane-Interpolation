import EPI.TailScale

/-! The complete degree and deficit portion of (12.6), including the separate lower bounds for the residual coordinate. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b : ℤ}

theorem Data.base (h : Data d m a b) :
    scale m - 27 < ell d m a ∧ (ell d m a:ℝ) < scale m + 27 := by
  have r := h.table.base
  rw [abs_lt,caps,w] at r
  split at r
  · simp only [first] at r; constructor <;> linarith
  · simp only [second] at r; constructor <;> linarith

theorem Data.fast_degree (h : Data d m a b) : 12*scale m < tf d m a b := by
  have z : (tf d m a b:ℝ) = 14*(ell d m a:ℝ)+4*s d m a b-11*κ d m a b := by
    exact_mod_cast (degrees ..).2
  have t : (κ d m a b:ℝ) ≤ 53 := by exact_mod_cast h.k_bounds.2.1
  have u : (-25:ℝ) ≤ s d m a b := by exact_mod_cast h.auxiliary.1
  linarith only [z,t,u,h.scale_pos,h.base.1]

theorem Data.total_deficit (h : Data d m a b) :
    3.20*scale m < δ d m a b ∧ (δ d m a b:ℝ) < 5.545*scale m := by
  have y := h.scale_pos
  have p : 0 < scale m := by linarith
  have l := mul_le_mul_of_nonneg_right h.choice.inside.1 p.le
  have g := mul_lt_mul_of_pos_right h.choice.inside.2 p
  have v := h.auxiliary.2.2.2.2
  rw [h.deficit]
  constructor
  · have c := h.round_bound
    unfold bound at c
    split at c
    · have t : (t d m a b)^2 ≤ 19^2 := by nlinarith [c.1,c.2]
      linarith only [t,y,l,v.1]
    next k =>
      have t : (t d m a b)^2 ≤ 32^2 := by nlinarith [c.1,c.2]
      linarith only [t,h.scale_long k,l,v.1]
  · linarith only [g,v.2,y,sq_nonneg (t d m a b)]

theorem Data.size (h : Data d m a b) : Size d m a b (scale m) :=
  ⟨h.scale_pos,h.a_bounds.1,h.b_bounds.1,h.a_bounds.2,h.b_bounds.2,
    h.total_deficit,h.slow_degree,h.fast_degree⟩

theorem Data.ell_bounds (h : Data d m a b) :
    520 < ell d m a ∧ (200000 ≤ m → 1771 < ell d m a) := by
  have c := h.table.base
  rw [abs_lt,caps,w] at c
  have j := h.scale_pos
  split at c
  next t =>
    simp only [first] at c
    have v : (520:ℝ) < ell d m a := by linarith
    exact ⟨by exact_mod_cast v,fun x => (not_lt.mpr x t).elim⟩
  next t =>
    simp only [second] at c
    have v : (1771:ℝ) < ell d m a := by linarith [h.scale_long t]
    have u : 1771 < ell d m a := by exact_mod_cast v
    exact ⟨by omega,fun _ => u⟩

end
end EPI.Tail
