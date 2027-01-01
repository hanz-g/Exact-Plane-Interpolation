import BiranIIIdealOrder
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Pullback along the affine chart of the exceptional divisor selected
    by y−y(p). The universal test curve through each affine direction
    has that coordinate equal to its parameter. -/
namespace BiranII
open Module
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  (T : Frame K A) (p : A →ₐ[K] K)

theorem chart_parameter (z : K) :
    chartMove T p (z,1) (centerFun p T.y) = PowerSeries.X := by
  have e : direction T (z,1) (centerFun p T.y) = 1 := by
    rw [centerFun,map_sub,derivation_constant _ (direction_rule T (z,1)),sub_zero]
    change z • T.X T.y + (1 : K) • T.Y T.y = 1
    rw [T.xy,T.yy,smul_zero,zero_add,one_smul]
  have g : direction T (z,1) 1 = 0 := by
    simpa using derivation_constant _ (direction_rule T (z,1)) 1
  ext n
  cases n with
  | zero =>
    rw [chart_origin,PowerSeries.coeff_X,ite_eq_right (by decide : (0:ℕ) ≠ 1)]
    exact (mem_atPoint p).mp (center_mem p T.y)
  | succ n =>
    rw [chartMove,exp_coeff,pow_succ,mul_apply_eq_comp,e]
    cases n with
    | zero => simp
    | succ n => simp [pow_succ,g,PowerSeries.coeff_X]

theorem detects_affine {j : ℕ} (c : Layer K j) (h : ∀ z : K, homValue c (z,1) = 0) : c = 0 := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  have e : polynomialChart K (j+1) c = 0 := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_zero,← univ_chart]
    exact h z
  exact polynomialChart_injective (e.trans (map_zero _).symm)

theorem exceptional_cancel (h : cotangentIdentity T p) (n r : ℕ) {a : A}
    (ha : centerFun p T.y ^ r * a ∈ atPoint p ^ (r+n)) : a ∈ atPoint p ^ n := by
  apply (chart_ideal_iff T p h a n).mpr
  intro j hj
  apply detects_affine
  intro z
  rw [← chart_binomial]
  have e := arc_divisibility p (chartMove T p (z,1)) (chart_origin T p (z,1)) (r+n) ha
  rw [map_mul,map_pow,chart_parameter,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ PowerSeries.X_ne_zero)] at e
  exact PowerSeries.X_pow_dvd_iff.mp e j hj
end
end BiranII
