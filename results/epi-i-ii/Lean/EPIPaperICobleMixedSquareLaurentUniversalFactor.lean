import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-! Universal mixed square graph factorization using the literal
Laurent localization of the base polynomial. Prove the lift in an
abstract target ring to avoid elaborating Laurent evaluation in a
concrete quotient while proving the universal relations. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open LaurentPolynomial
open scoped Polynomial
universe u
variable (K Q : Type u) [CommRing K] [CommRing Q]

private theorem mixedSquareLaurentLift (g : K[X]→+*Q) (z : Q)
    (h : (g Polynomial.X)^2*z=1) :
    ∃ F : LaurentPolynomial K→+*Q,
      F.comp (Polynomial.toLaurent : K[X]→+*LaurentPolynomial K)=g ∧
      F (LaurentPolynomial.T (-2 : ℤ))=z := by
  let x := g Polynomial.X
  let u : Qˣ :=
    ⟨x,x*z,(by calc
      x*(x*z)=x^2*z := by ring
      _=1 := h),
      (by calc
        (x*z)*x=x^2*z := by ring
        _=1 := h)⟩
  have hu : IsUnit (g Polynomial.X) := u.isUnit
  let F : LaurentPolynomial K→+*Q :=
    IsLocalization.Away.lift (S := LaurentPolynomial K) (g := g) (Polynomial.X : K[X]) hu
  have hc : F.comp (Polynomial.toLaurent : K[X]→+*LaurentPolynomial K)=g :=
    IsLocalization.Away.lift_comp (S := LaurentPolynomial K) (Polynomial.X : K[X]) hu
  have hX : F (LaurentPolynomial.T (2 : ℤ))=x^2 :=
    (congrArg F (Polynomial.toLaurent_X_pow (R := K) 2).symm).trans
      ((DFunLike.congr_fun hc ((Polynomial.X : K[X])^2)).trans (map_pow g _ 2))
  have ht : (LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial K)*LaurentPolynomial.T (-2)=1 :=
    (LaurentPolynomial.T_add 2 (-2)).symm.trans
      (by rw [show (2 : ℤ)+(-2)=0 by decide,LaurentPolynomial.T_zero])
  have hL : x^2 * F (LaurentPolynomial.T (-2))=1 :=
    (congrArg (fun w : Q => w*F (LaurentPolynomial.T (-2))) hX).symm.trans
      ((map_mul F _ _).symm.trans ((congrArg F ht).trans (map_one F)))
  exact ⟨F,hc,(hu.pow 2).mul_left_cancel (hL.trans h.symm)⟩

theorem actual_mixed_square_graph_universal_factor
    (e : (K[X])[X]→+*Q)
    (h : (e (Polynomial.C (Polynomial.X : K[X])))^2 * e Polynomial.X=1) :
    ∃ F : LaurentPolynomial K→+*Q,
      F.comp (Polynomial.eval₂RingHom
        (Polynomial.toLaurent : K[X]→+*LaurentPolynomial K)
        (LaurentPolynomial.T (-2 : ℤ)))=e := by
  let g : K[X]→+*Q := e.comp (Polynomial.C : K[X]→+*(K[X])[X])
  obtain ⟨F,hc,hz⟩ := mixedSquareLaurentLift K Q g (e Polynomial.X) h
  let E : (K[X])[X]→+*LaurentPolynomial K :=
    Polynomial.eval₂RingHom Polynomial.toLaurent (LaurentPolynomial.T (-2 : ℤ))
  refine ⟨F,?_⟩
  change F.comp E=e
  apply Polynomial.ringHom_ext
  · intro a
    change F (E (Polynomial.C a))=e (Polynomial.C a)
    have hE : E (Polynomial.C a)=Polynomial.toLaurent a := Polynomial.eval₂_C _ _
    exact (congrArg F hE).trans (DFunLike.congr_fun hc a)
  · change F (E Polynomial.X)=e Polynomial.X
    have hE : E Polynomial.X=LaurentPolynomial.T (-2 : ℤ) := Polynomial.eval₂_X _ _
    exact (congrArg F hE).trans hz

end EPIPaperI.CobleSecondBlowupChart
