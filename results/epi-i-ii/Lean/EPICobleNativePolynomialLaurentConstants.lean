import EPIPaperICobleStandardBinaryProjLaurent
import EPICobleBinaryTwistPairDegZeroNeg

/-! The exact localization ring used on the native binary overlap has the
same Laurent coefficient comparison. Thus two compatible unshifted
polynomial restrictions are one and the same constant. -/
noncomputable section
namespace EPI.CobleNativePolynomialLaurentConstants
open EPIPaperI.CobleSecondBlowupChart EPI.CobleBinaryTwistPairDegZeroNeg
open LaurentPolynomial
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [CommRing K]

abbrev nativeBinaryLaurentToLaurentPolynomial :
    standardBinaryLaurentRing K →+* LaurentPolynomial K := by
  let l : Polynomial K →+* LaurentPolynomial K := Polynomial.toLaurent
  have hx : l (Polynomial.X : Polynomial K) = (LaurentPolynomial.T 1 : LaurentPolynomial K) :=
    Polynomial.toLaurent_X
  have hu : IsUnit (l (Polynomial.X : Polynomial K)) := by
    rw [hx]
    exact LaurentPolynomial.isUnit_T 1
  exact IsLocalization.Away.lift (Polynomial.X : Polynomial K) hu

theorem native_binary_laurent_comp_a :
    (nativeBinaryLaurentToLaurentPolynomial K).comp
      (algebraMap (Polynomial K) (standardBinaryLaurentRing K)) = Polynomial.toLaurent := by
  exact IsLocalization.Away.lift_comp (Polynomial.X : Polynomial K) _

theorem native_binary_laurent_comp_b :
    (nativeBinaryLaurentToLaurentPolynomial K).comp (standardBinaryLaurentReverse K) =
      (LaurentPolynomial.invert : LaurentPolynomial K ≃ₐ[K] LaurentPolynomial K).toRingHom.comp Polynomial.toLaurent := by
  let P := Polynomial K
  let A := standardBinaryLaurentRing K
  let ϕ := nativeBinaryLaurentToLaurentPolynomial K
  let i : P →+* A := algebraMap P A
  let v : A := IsLocalization.Away.invSelf (Polynomial.X : P)
  let r : K →+* A := i.comp Polynomial.C
  let B := standardBinaryLaurentReverse K
  have ha : ϕ.comp i = Polynomial.toLaurent := native_binary_laurent_comp_a K
  have haX : ϕ (i Polynomial.X) = (LaurentPolynomial.T 1 : LaurentPolynomial K) :=
    (RingHom.congr_fun ha Polynomial.X).trans Polynomial.toLaurent_X
  have hv₀ := congrArg ϕ (IsLocalization.Away.mul_invSelf (S := A) (Polynomial.X : P))
  have hv₁ : (LaurentPolynomial.T 1 : LaurentPolynomial K)*ϕ v = 1 := by
    change ϕ (i Polynomial.X*v) = ϕ 1 at hv₀
    rw [map_mul,map_one,haX] at hv₀
    exact hv₀
  have hTT : (LaurentPolynomial.T 1 : LaurentPolynomial K)*LaurentPolynomial.T (-1) = 1 :=
    (LaurentPolynomial.T_add 1 (-1)).symm.trans (by
      rw [show (1:ℤ)+(-1) = 0 by decide,LaurentPolynomial.T_zero])
  have hv : ϕ v = (LaurentPolynomial.T (-1) : LaurentPolynomial K) :=
    (LaurentPolynomial.isUnit_T 1).mul_left_cancel (hv₁.trans hTT.symm)
  apply Polynomial.ringHom_ext
  · intro c
    change ϕ (B (Polynomial.C c)) = LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C c))
    calc
      _ = ϕ (i (Polynomial.C c)) := congrArg ϕ (Polynomial.eval₂_C r v)
      _ = LaurentPolynomial.C c := (RingHom.congr_fun ha (Polynomial.C c)).trans (Polynomial.toLaurent_C c)
      _ = _ := by rw [Polynomial.toLaurent_C,LaurentPolynomial.invert_C]
  · change ϕ (B Polynomial.X) = LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.X : P))
    calc
      _ = ϕ v := congrArg ϕ (Polynomial.eval₂_X r v)
      _ = LaurentPolynomial.T (-1) := hv
      _ = _ := by rw [Polynomial.toLaurent_X,LaurentPolynomial.invert_T]

theorem native_binary_compatible_polynomials_are_same_constant
    (p q : Polynomial K)
    (h : algebraMap (Polynomial K) (standardBinaryLaurentRing K) p = standardBinaryLaurentReverse K q) :
    ∃ c : K, p = Polynomial.C c ∧ q = Polynomial.C c := by
  apply binary_zero_twist_same_constant_on_both_polynomial_charts
  exact (RingHom.congr_fun (native_binary_laurent_comp_a K) p).symm.trans
    ((congrArg (nativeBinaryLaurentToLaurentPolynomial K) h).trans
      (RingHom.congr_fun (native_binary_laurent_comp_b K) q))

end EPI.CobleNativePolynomialLaurentConstants
