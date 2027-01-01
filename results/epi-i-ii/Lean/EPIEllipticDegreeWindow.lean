import EPIEllipticLimitingEntries
import Mathlib.RingTheory.PowerSeries.Basic

/-! A finite box for every coefficient of the rescaled Fourier expansion. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

def window (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (j : ℕ) (A : ℤ) :
    Set (ℤ × ℕ) := {y | energy n h N l y.1 y.2 j ≤ A}

theorem window_finite (b : Balanced n h l) (m : 0 < n) (N : ℤ) (j : ℕ) (A : ℤ) :
    (window n h N l j A).Finite := by
  let B := A - h*n*weight N l j
  refine ((Set.finite_Icc (-B) B).prod (Set.finite_Iic B.toNat)).subset ?_
  rintro ⟨u,e⟩ g
  change energy n h N l u e j ≤ A at g
  unfold energy fibreEnergy at g
  have r : u^2+(e:ℤ)^2 ≤ B := by
    have a : (1:ℤ) ≤ n := by omega
    have c : 1 ≤ h := b.height
    dsimp [B]
    nlinarith only [g,mul_le_mul_of_nonneg_right a (sq_nonneg u),
      mul_le_mul_of_nonneg_right c (sq_nonneg (e:ℤ))]
  have t : -u ≤ u^2 ∧ u ≤ u^2 := by
    rcases lt_trichotomy u 0 with f|rfl|f
    · have := mul_nonneg_of_nonpos_of_nonpos f.le (show u+1 ≤ 0 by omega)
      constructor <;> nlinarith
    · simp
    have := mul_nonneg f.le (show 0 ≤ u-1 by omega)
    constructor <;> nlinarith
  have a : (e:ℤ) ≤ (e:ℤ)^2 := by
    cases e with
    | zero => simp
    | succ e => push_cast; nlinarith
  change (-B ≤ u ∧ u ≤ B) ∧ e ≤ B.toNat
  have := sq_nonneg (e:ℤ)
  have := sq_nonneg u
  omega

def delay (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (v : ℤ) (d j : ℕ) (y : ℤ × ℕ) :=
  (energy n h N l y.1 y.2 j - energy n h N l v d d).toNat

theorem shift_exponent (b : Balanced n h l) (p : 2*N = n+h)
    (m : 0 < n) (g : Fundamental n N l v d) (o : Orbit n h v d u e)
    (y : j ≤ n) (z : j ≤ e) :
    (delay n h N l v d j (u,e) : ℤ) + energy n h N l v d d =
      energy n h N l u e j := by
  have a : energy n h N l v d d ≤ energy n h N l u e j := by
    rcases g.minimum b p m o y z with c|c
    · exact (c.eq b p g.bound).ge
    exact c.le
  unfold delay
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr a),sub_add_cancel]

end
end EPI.Elliptic
