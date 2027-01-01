import EPIPaperICobleMixedSquareLaurentUniversalFactor
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Scheme kernel of the two mixed cells of the original quadratic
seam. In the actual mixed chart the other coordinate is inverse square;
the algebraic kernel is the entire principal ideal, not merely a radical. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open LaurentPolynomial
open scoped Polynomial
universe u
variable (K : Type u) [CommRing K]

abbrev eulerMixedSquareGraphEval : (K[X])[X] →+* LaurentPolynomial K :=
  Polynomial.eval₂RingHom Polynomial.toLaurent (LaurentPolynomial.T (-2 : ℤ))

abbrev eulerMixedSquareGraphEquation : (K[X])[X] :=
  Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1

theorem eulerMixedSquareGraphEval_y :
    (eulerMixedSquareGraphEval K).comp (Polynomial.C : K[X]→+*(K[X])[X])=
      Polynomial.toLaurent := by
  apply RingHom.ext
  intro a
  exact Polynomial.eval₂_C _ _

theorem eulerMixedSquareGraphEval_z :
    (eulerMixedSquareGraphEval K).comp (Polynomial.mapRingHom (Polynomial.C : K→+*K[X]))=
      Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-2 : ℤ)) := by
  apply Polynomial.ringHom_ext
  · intro a
    change eulerMixedSquareGraphEval K ((Polynomial.mapRingHom (Polynomial.C : K→+*K[X])) (Polynomial.C a))=_
    have h₀ : (Polynomial.mapRingHom (Polynomial.C : K→+*K[X])) (Polynomial.C a)=Polynomial.C (Polynomial.C a) :=
      Polynomial.map_C _
    have h₁ : eulerMixedSquareGraphEval K (Polynomial.C (Polynomial.C a))=Polynomial.toLaurent (Polynomial.C a) :=
      Polynomial.eval₂_C _ _
    exact (congrArg (eulerMixedSquareGraphEval K) h₀).trans
      (h₁.trans ((Polynomial.toLaurent_C a).trans (Polynomial.eval₂_C _ _).symm))
  · change eulerMixedSquareGraphEval K ((Polynomial.mapRingHom (Polynomial.C : K→+*K[X])) Polynomial.X)=_
    have h₀ : (Polynomial.mapRingHom (Polynomial.C : K→+*K[X])) Polynomial.X=Polynomial.X :=
      Polynomial.map_X _
    exact (congrArg (eulerMixedSquareGraphEval K) h₀).trans
      ((Polynomial.eval₂_X _ _).trans (Polynomial.eval₂_X _ _).symm)

private theorem mixedGraphEquation_zero :
    eulerMixedSquareGraphEval K (eulerMixedSquareGraphEquation K)=0 := by
  change (Polynomial.eval₂RingHom (Polynomial.toLaurent : K[X]→+*LaurentPolynomial K)
    (LaurentPolynomial.T (-2 : ℤ)))
      (Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1)=0
  let E := eulerMixedSquareGraphEval K
  have h₀ : E (Polynomial.C ((Polynomial.X : K[X])^2))=LaurentPolynomial.T 2 :=
    (Polynomial.eval₂_C _ _).trans (Polynomial.toLaurent_X_pow 2)
  have h₁ : E Polynomial.X=LaurentPolynomial.T (-2) := Polynomial.eval₂_X _ _
  change E (Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1)=0
  rw [map_sub,map_mul,map_one,h₀,h₁,← LaurentPolynomial.T_add]
  rw [show (2 : ℤ)+(-2)=0 by decide,LaurentPolynomial.T_zero,sub_self]

private abbrev J := Ideal.span (Set.singleton (eulerMixedSquareGraphEquation K))
private abbrev Q := (K[X])[X] ⧸ J K
private abbrev q : (K[X])[X] →+* Q K := Ideal.Quotient.mk (J K)
private abbrev x : Q K := q K (Polynomial.C (Polynomial.X : K[X]))
private abbrev z : Q K := q K Polynomial.X

private theorem relation : x K ^ 2 * z K = 1 := by
  have h : q K (eulerMixedSquareGraphEquation K)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change q K (Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1)=0 at h
  simp only [map_sub,map_mul,map_one,map_pow] at h
  exact sub_eq_zero.mp h

theorem eulerMixedSquareGraphEval_kernel :
    RingHom.ker (eulerMixedSquareGraphEval K)=
      Ideal.span (Set.singleton (eulerMixedSquareGraphEquation K)) := by
  obtain ⟨F,h⟩ := actual_mixed_square_graph_universal_factor K (Q K) (q K) (relation K)
  change F.comp (eulerMixedSquareGraphEval K)=q K at h
  apply le_antisymm
  · intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (DFunLike.congr_fun h a).symm.trans
      ((congrArg F (RingHom.mem_ker.mp ha)).trans (map_zero F))
  · apply Ideal.span_le.mpr
    intro a ha
    have ha' : a=eulerMixedSquareGraphEquation K := Set.mem_singleton_iff.mp ha
    exact RingHom.mem_ker.mpr ((congrArg (eulerMixedSquareGraphEval K) ha').trans (mixedGraphEquation_zero K))

end EPIPaperI.CobleSecondBlowupChart
