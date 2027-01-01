import EPIProductTwistLaurentBounds

/-! On the two standard affine lines of the same binary projective line,
degree zero gives the SAME scalar at either end; a negative degree
forces both chart coefficients to vanish. This is the local Laurent
consumer for the original E_i section comparison. -/
noncomputable section
namespace EPI.CobleBinaryTwistPairDegZeroNeg
open LaurentPolynomial EPI.ProductTwistLaurentBounds
open scoped Polynomial
set_option autoImplicit false
universe u
variable {K : Type u} [CommRing K]

theorem binary_negative_twist_two_polynomial_coefficients_zero
    (p q : K[X]) (n : ℤ) (hn : n < 0)
    (h : p.toLaurent = LaurentPolynomial.invert q.toLaurent * T n) :
    p = 0 ∧ q = 0 := by
  have hp : p = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    exact (twist_coeff_zero_of_gt p q n h (i := i) (by omega)).trans (Polynomial.coeff_zero i).symm
  have hq : LaurentPolynomial.invert q.toLaurent * T n = 0 * T n :=
    h.symm.trans (by rw [hp,map_zero,zero_mul])
  refine ⟨hp,Polynomial.toLaurent_injective (LaurentPolynomial.invert.injective ?_)⟩
  rw [map_zero,map_zero]
  exact (LaurentPolynomial.isUnit_T n).mul_right_cancel hq

theorem binary_zero_twist_same_constant_on_both_polynomial_charts
    (p q : K[X]) (h : p.toLaurent = LaurentPolynomial.invert q.toLaurent) :
    ∃ c : K, p = Polynomial.C c ∧ q = Polynomial.C c := by
  let c := p.coeff 0
  have hShift : p.toLaurent = LaurentPolynomial.invert q.toLaurent * T 0 := by
    rw [LaurentPolynomial.T_zero,mul_one]
    exact h
  have hp : p = Polynomial.C c := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    cases i with
    | zero => exact (show (Polynomial.C c).coeff 0 = c from Polynomial.coeff_C_zero).symm
    | succ i =>
      exact (twist_coeff_zero_of_gt p q 0 hShift (i := i+1) (by omega)).trans
        (Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero i)).symm
  refine ⟨c,hp,Polynomial.toLaurent_injective (LaurentPolynomial.invert.injective ?_)⟩
  rw [Polynomial.toLaurent_C,LaurentPolynomial.invert_C]
  exact h.symm.trans ((congrArg Polynomial.toLaurent hp).trans (Polynomial.toLaurent_C c))

end EPI.CobleBinaryTwistPairDegZeroNeg
