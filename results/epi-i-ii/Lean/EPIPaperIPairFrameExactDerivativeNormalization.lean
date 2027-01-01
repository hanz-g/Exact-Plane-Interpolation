import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The cancellation of the affine frame factors in Paper I (13.4). This does not construct the
common degree-zero scalar from a geometric section. The two ends are kept distinct throughout. -/
namespace EPIPaperI.PairFrameExactDerivativeNormalization
open Polynomial
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K]

theorem pair_derivative_readback (a b : K) (R : K[X]) :
    let P := ((X - C a) * (X - C b)) * R
    P.derivative.eval a = (a - b) * R.eval a ∧
      P.derivative.eval b = (b - a) * R.eval b := by
  dsimp only
  constructor <;> simp

theorem normalize_one_frame (c v q r φ : K) (t w j : ℕ)
    (hq : q ≠ 0) (hr : r ≠ 0) (hφ : φ ≠ 0) (hj : 2 * j ≤ t)
    (hv : v = c * (q ^ (t - 2 * j) * φ ^ w * r ^ t)) :
    v / ((q * r)^t * φ^w) = c / q^(2*j) := by
  have hdiv : q^(t - 2 * j) * q^(2 * j) = q^t := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hq hr)) (pow_ne_zero _ hφ))
    (pow_ne_zero _ hq)).mpr
  rw [hv, mul_pow]
  calc
    _ = c * ((q^(t - 2*j) * q^(2*j)) * r^t * φ^w) := by ring
    _ = _ := by rw [hdiv]

/-- With the actual per-end factorization supplied, the same coefficient
of the ϑ-polynomial is divided by the manuscript's exact P′ and Φ0
powers. The residual sign is raised to the even exponent 2j. -/
theorem pair_frame_normalization
    (a b φa φb c va vb : K) (R : K[X]) (t w j : ℕ)
    (hab : a ≠ b) (ha : R.eval a ≠ 0) (hb : R.eval b ≠ 0)
    (hφa : φa ≠ 0) (hφb : φb ≠ 0) (hj : 2*j ≤ t)
    (hva : va = c * ((a-b)^(t-2*j) * φa^w * (R.eval a)^t))
    (hvb : vb = c * ((b-a)^(t-2*j) * φb^w * (R.eval b)^t)) :
    let P := ((X - C a) * (X - C b)) * R
    va / ((P.derivative.eval a)^t * φa^w) =
      vb / ((P.derivative.eval b)^t * φb^w) := by
  obtain ⟨hda,hdb⟩ := pair_derivative_readback a b R
  dsimp only at hda hdb ⊢
  rw [hda,hdb,normalize_one_frame c va (a-b) (R.eval a) φa t w j
    (sub_ne_zero.mpr hab) ha hφa hj hva,
    normalize_one_frame c vb (b-a) (R.eval b) φb t w j
      (sub_ne_zero.mpr hab.symm) hb hφb hj hvb]
  have heven : Even (2*j) := ⟨j, by omega⟩
  rw [show b-a = -(a-b) by ring, heven.neg_pow]

end
end EPIPaperI.PairFrameExactDerivativeNormalization
