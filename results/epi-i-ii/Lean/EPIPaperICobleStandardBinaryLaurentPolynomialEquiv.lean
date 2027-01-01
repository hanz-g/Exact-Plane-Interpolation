import EPIPaperICobleStandardBinaryProjLaurent
import Mathlib.Algebra.Polynomial.Laurent

/-! Literal localization-to-Laurent-polynomial equivalence for the
same binary overlap.  The two arrows are precisely toLaurent and
the inversion of toLaurent, so downstream native coefficient proofs
use the actual LaurentPolynomial ring. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial
open scoped AlgebraicGeometry Polynomial LaurentPolynomial
universe u
variable (D : Type u) [CommRing D]
private abbrev L := standardBinaryLaurentRing D
private abbrev P := D[X]

def standardBinaryLaurentPolynomialEquiv : L D ≃ₐ[P D] LaurentPolynomial D :=
  IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : D[X])) (L D) (LaurentPolynomial D)

theorem standardBinaryLaurentPolynomialEquiv_forward (p : P D) :
    standardBinaryLaurentPolynomialEquiv D (algebraMap (P D) (L D) p)=Polynomial.toLaurent p :=
  (standardBinaryLaurentPolynomialEquiv D).commutes p

theorem standardBinaryLaurentPolynomialEquiv_inverse_coord :
    standardBinaryLaurentPolynomialEquiv D (IsLocalization.Away.invSelf (Polynomial.X : P D))=
      LaurentPolynomial.T (-1 : ℤ) := by
  let E := standardBinaryLaurentPolynomialEquiv D
  let x : P D := Polynomial.X
  have H := congrArg E (IsLocalization.Away.mul_invSelf x)
  have hx : E (algebraMap (P D) (L D) x)=(LaurentPolynomial.T 1 : LaurentPolynomial D) :=
    (standardBinaryLaurentPolynomialEquiv_forward D x).trans Polynomial.toLaurent_X
  have hL : (LaurentPolynomial.T 1 : LaurentPolynomial D)*E (IsLocalization.Away.invSelf x)=1 :=
    (congrArg (fun z => z*E (IsLocalization.Away.invSelf x)) hx).symm.trans
      ((map_mul E _ _).symm.trans (H.trans (map_one E)))
  have hR : (LaurentPolynomial.T 1 : LaurentPolynomial D)*LaurentPolynomial.T (-1)=1 :=
    (LaurentPolynomial.T_add 1 (-1)).symm.trans (by simp)
  exact (LaurentPolynomial.isUnit_T (R := D) 1).mul_left_cancel (hL.trans hR.symm)

theorem standardBinaryLaurentPolynomialEquiv_reverse :
    (standardBinaryLaurentPolynomialEquiv D).toRingHom.comp (standardBinaryLaurentReverse D) =
      (LaurentPolynomial.invert (R := D)).toRingEquiv.toRingHom.comp Polynomial.toLaurent := by
  apply Polynomial.ringHom_ext
  · intro d
    let E := standardBinaryLaurentPolynomialEquiv D
    change E ((standardBinaryLaurentReverse D) (Polynomial.C d)) =
      LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C d))
    exact (congrArg E (Polynomial.eval₂_C _ _)).trans
      ((standardBinaryLaurentPolynomialEquiv_forward D (Polynomial.C d)).trans
        (by rw [Polynomial.toLaurent_C,LaurentPolynomial.invert_C]))
  · let E := standardBinaryLaurentPolynomialEquiv D
    change E ((standardBinaryLaurentReverse D) Polynomial.X) =
      LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.X : D[X]))
    exact (congrArg E (Polynomial.eval₂_X _ _)).trans
      ((standardBinaryLaurentPolynomialEquiv_inverse_coord D).trans
        (by rw [Polynomial.toLaurent_X,LaurentPolynomial.invert_T]))

end EPIPaperI.CobleSecondBlowupChart
