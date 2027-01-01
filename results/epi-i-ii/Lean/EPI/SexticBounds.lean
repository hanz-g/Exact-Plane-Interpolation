import EPI.Pell
import Mathlib.Analysis.Real.Sqrt

/-! Tight integer-only tests for the unique remaining degree. -/
namespace EPI.Sextic
set_option autoImplicit false
open Real

variable {d m : ℤ}

theorem strip_real (hd : 0 ≤ d) (hm : 0 < m) : Strip d m ↔
    0 < (d : ℝ) - √10 * m ∧ (d : ℝ) - √10 * m < √10 - 3 := by
  have a : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have b : (0 : ℝ) < m := by exact_mod_cast hm
  have g : 10*m^2 < d^2 ↔ √10 * (m : ℝ) < d := by
    rw [← sq_lt_sq₀ (by positivity : (0 : ℝ) ≤ √10 * m) a,mul_pow,sq_sqrt (by norm_num)]
    norm_cast
  have f : (d+3)^2 < 10*(m+1)^2 ↔ (d : ℝ)+3 < √10 * (m+1) := by
    rw [← sq_lt_sq₀ (by positivity : (0 : ℝ) ≤ d+3) (by positivity : (0 : ℝ) ≤ √10 * (m+1)),
      mul_pow,sq_sqrt (by norm_num)]
    norm_cast
  rw [Strip,g,f,and_iff_right hd,and_iff_right hm,sub_pos]
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

theorem Strip.transformed (a : Strip d m) :
    √10 * (x d m : ℝ) < r d m ∧ (r d m : ℝ) < √10 * x d m + √10 + 3 := by
  have e := (strip_real a.1 a.2.1).mp a
  have ha : (0 : ℝ) < 19 + 6 * √10 := by positivity
  have hb := mul_lt_mul_of_pos_left e.2 ha
  have hc := mul_pos ha e.1
  have hq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
  unfold x r
  push_cast
  constructor <;> linarith [congrArg (fun z : ℝ => z * (m : ℝ)) hq]

theorem Strip.p_bounds (a : Strip d m) (le : m ≤ 25000) : 0 ≤ p d m ∧ p d m ≤ 28 := by
  have e := (divisions d m).2.2.2.2.2.2.1
  have rpos := a.r₂_pos
  have mp := a.2.1
  have dp := a.1
  have tr := (transform d m).1
  constructor
  · omega
  by_contra! hi
  have b : 2280*(m+1)+57 ≤ 721*(d+3) := by omega
  have c := mul_self_le_mul_self (show 0 ≤ 2280*(m+1)+57 by omega) b
  have v := mul_le_mul_of_nonneg_right (show 10*(m+1) ≤ 2*2280*57 by omega)
    (show 0 ≤ m+1 by omega)
  linarith [a.2.2.2]

theorem Strip.h_zero (a : Strip d m) (hx : h d m = 0) :
    (d = 19 ∧ m = 6) ∨ (d = 38 ∧ m = 12) ∨
    (d = 57 ∧ m = 18) ∨ (d = 76 ∧ m = 24) ∨
    (d = 95 ∧ m = 30) ∨ (d = 136 ∧ m = 43) ∨ (d = 155 ∧ m = 49) := by
  have t := a.r_pos
  have v := a.x_nonneg
  have s₀ := a.2.2.1
  have nr := norm d m
  unfold square at nr
  have e : 10 * x d m ^ 2 < r d m ^ 2 := by omega
  unfold h s at hx
  have l : r d m ≤ 5 := by omega
  have b := mul_self_le_mul_self t.le l
  have k : x d m ≤ 1 := by nlinarith
  have j : x d m = 1 → 4 ≤ r d m := by intro hw;nlinarith
  have f := (transform d m).2.2.1
  have g := (transform d m).2.2.2.1
  rcases show x d m = 0 ∨ x d m = 1 by omega with t₁|t₁ <;> omega

end EPI.Sextic
