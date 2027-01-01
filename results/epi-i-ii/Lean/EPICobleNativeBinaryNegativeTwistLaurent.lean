import EPICobleNativePolynomialLaurentConstants

/-! Negative degree on the precise native binary overlap, in its
actual Localization.Away X coefficient ring. No independent choice
of Laurent direction: the right restriction is the already verified
reciprocal arrow. The relevant exponent in §13.3 is r=t-ℓ>0. -/
noncomputable section
namespace EPI.CobleNativeBinaryNegativeTwistLaurent
open EPIPaperI.CobleSecondBlowupChart EPI.CobleNativePolynomialLaurentConstants
open EPI.CobleBinaryTwistPairDegZeroNeg LaurentPolynomial
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [CommRing K]

private theorem native_binary_laurent_inverse_variable :
    nativeBinaryLaurentToLaurentPolynomial K
      (IsLocalization.Away.invSelf (S := standardBinaryLaurentRing K) (Polynomial.X : Polynomial K)) =
    (LaurentPolynomial.T (-1) : LaurentPolynomial K) := by
  let A := standardBinaryLaurentRing K
  let i : Polynomial K →+* A := algebraMap _ _
  let ϕ := nativeBinaryLaurentToLaurentPolynomial K
  let x : Polynomial K := Polynomial.X
  let v : A := IsLocalization.Away.invSelf x
  have hX : ϕ (i x) = (LaurentPolynomial.T 1 : LaurentPolynomial K) :=
    (RingHom.congr_fun (native_binary_laurent_comp_a K) x).trans Polynomial.toLaurent_X
  have h := congrArg ϕ (IsLocalization.Away.mul_invSelf (S := A) x)
  change ϕ (i x*v) = ϕ 1 at h
  rw [map_mul,map_one,hX] at h
  have hTT : (LaurentPolynomial.T 1 : LaurentPolynomial K)*LaurentPolynomial.T (-1) = 1 :=
    (LaurentPolynomial.T_add 1 (-1)).symm.trans (by
      rw [show (1:ℤ)+(-1) = 0 by decide,LaurentPolynomial.T_zero])
  exact (LaurentPolynomial.isUnit_T 1).mul_left_cancel (h.trans hTT.symm)

theorem native_binary_compatible_negative_twist_polynomials_zero
    (p q : Polynomial K) (r : ℕ) (hr : 0 < r)
    (h : algebraMap (Polynomial K) (standardBinaryLaurentRing K) p =
      standardBinaryLaurentReverse K q *
        (IsLocalization.Away.invSelf (S := standardBinaryLaurentRing K) (Polynomial.X : Polynomial K))^r) :
    p = 0 ∧ q = 0 := by
  let ϕ := nativeBinaryLaurentToLaurentPolynomial K
  let a := algebraMap (Polynomial K) (standardBinaryLaurentRing K)
  let b := standardBinaryLaurentReverse K
  let v : standardBinaryLaurentRing K := IsLocalization.Away.invSelf (Polynomial.X : Polynomial K)
  have hA : ϕ (a p) = Polynomial.toLaurent p :=
    RingHom.congr_fun (native_binary_laurent_comp_a K) p
  have hB : ϕ (b q) = LaurentPolynomial.invert (Polynomial.toLaurent q) :=
    RingHom.congr_fun (native_binary_laurent_comp_b K) q
  have hV : ϕ v = LaurentPolynomial.T (-1) := native_binary_laurent_inverse_variable K
  have hVp : ϕ (v^r) = LaurentPolynomial.T (-(r : ℤ)) := by
    simp only [map_pow,hV,LaurentPolynomial.T_pow,mul_neg_one]
  have hL : p.toLaurent = LaurentPolynomial.invert q.toLaurent * LaurentPolynomial.T (-(r : ℤ)) :=
    hA.symm.trans ((congrArg ϕ h).trans ((map_mul ϕ (b q) (v^r)).trans
      (congrArg₂ (·*·) hB hVp)))
  exact binary_negative_twist_two_polynomial_coefficients_zero p q (-(r : ℤ)) (by omega) hL

end EPI.CobleNativeBinaryNegativeTwistLaurent
