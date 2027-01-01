import EPI.TailErrors

/-! An outer polytope for η and the lattice parameters. The bounds in this file are affine or use one signed product. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b : ℤ}

theorem Data.auxiliary (h : Data d m a b) :
    -25 ≤ s d m a b ∧ s d m a b ≤ 34 ∧
    -0.062 < g d m a b ∧ g d m a b < -0.030 ∧
    -1 < 9/8+(s d m a b:ℝ)*g d m a b ∧ 9/8+(s d m a b:ℝ)*g d m a b < 2.68 := by
  have u := h.affine
  have i : (-25:ℝ) ≤ s d m a b := by linarith
  have j : (s d m a b:ℝ)<35 := by linarith
  have l : s d m a b < 35 := by exact_mod_cast j
  have v : (s d m a b:ℝ) ≤ 34 := by exact_mod_cast (show s d m a b ≤ 34 by omega)
  have k : -0.062 < g d m a b ∧ g d m a b < -0.030 := by
    unfold g
    constructor <;> linarith
  have z : g d m a b ≤ 0 := by linarith
  refine ⟨by exact_mod_cast i,by omega,k.1,k.2,?_,?_⟩
  · linarith [mul_le_mul_of_nonpos_right v z]
  · linarith [mul_le_mul_of_nonpos_right i z]

structure Box (E S K T F V W D : ℝ) : Prop where
  eta : 0 ≤ E ∧ E ≤ 0.162278
  left : 351.72513*E-24.99857 ≤ S
  right : S ≤ 351.72515*E-22.99556
  offset : T = K + 1/2 - 12*S/19
  fast : 19*F = S-14*E-3*K
  slow : 19*V = 97*E-11*S+14*K
  base : W = E-4*F
  target : 0.761 ≤ D ∧ D ≤ 0.84

theorem Data.box (h : Data d m a b) :
    Box (η d m) (s d m a b) (κ d m a b) (t d m a b) (u m a)
      (v m b) (w d m a) (target d m a b (scale m)) := by
  obtain ⟨i,j,o,p⟩ := h.affine
  obtain ⟨x,y,f⟩ := errors_exact d m a b
  have l := target_bounds d m a b (scale m)
  exact ⟨⟨i,j⟩,o,p,rfl,x,y,f,by linarith,by linarith⟩

theorem Data.round_bound (h : Data d m a b) :
    -19 ≤ t d m a b ∧ t d m a b < bound m := h.choice.band

theorem Data.k_bounds (h : Data d m a b) :
    -40 ≤ κ d m a b ∧ κ d m a b ≤ 53 ∧
    (m < 200000 → κ d m a b ≤ 40) := by
  have q := h.auxiliary
  have z := h.round_bound
  have y : (-25:ℝ) ≤ s d m a b := by exact_mod_cast q.1
  have w : (s d m a b:ℝ) ≤ 34 := by exact_mod_cast q.2.1
  unfold t width bound at z
  split at z
  · have l : (-40:ℝ) ≤ κ d m a b ∧ (κ d m a b:ℝ) ≤ 40 := by constructor <;> linarith
    have b : -40 ≤ κ d m a b ∧ κ d m a b ≤ 40 := by exact_mod_cast l
    omega
  next g =>
    have l : (-40:ℝ) ≤ κ d m a b ∧ (κ d m a b:ℝ) ≤ 53 := by constructor <;> linarith
    exact ⟨by exact_mod_cast l.1,by exact_mod_cast l.2,fun i => (g i).elim⟩

end
end EPI.Tail
