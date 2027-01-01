import EPIPaperICobleSecondNativeExceptionalPolynomial
import EPIPaperICobleSecondBlowupNativeQuotientTransition

/-! For the actual two-generator affine centre, the polynomial variable
on a native exceptional chart is the reduction of the actual degree-one
ratio, not an unspecified coefficient-preserving polynomial coordinate. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open BiranII
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] [IsDomain A]

theorem nativeExceptionalChart_polynomial_of_actualPair
    (I : Ideal A) (a b : A) (hI : I = seamPairIdeal a b)
    (t s : actualReesIndex I) (ht : t.val = a) (hs : s.val = b)
    (hr : ∀ x : A, b * x ∈ Ideal.span (Set.singleton a) →
      x ∈ Ideal.span (Set.singleton a)) :
    ∃ E : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X],
      (∀ c : A ⧸ I, E (nativeExceptionalChartBase I t c) = Polynomial.C c) ∧
      E (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) = Polynomial.X := by
  have ha : a ≠ 0 := ht ▸ t.property.2
  have hb : b ≠ 0 := hs ▸ s.property.2
  subst I
  have hT : t = seamPairFirstIndex a b ha := Subtype.ext ht
  have hS : s = seamPairSecondIndex a b hb := Subtype.ext hs
  subst t
  subst s
  let J := seamPairIdeal a b
  let t := seamPairFirstIndex a b ha
  let s := seamPairSecondIndex a b hb
  let B := actualReesChart J t
  let E₀ : (A[X] ⧸ seamRelationIdeal a b) ≃+* B :=
    seamPairQuotientNativeEquiv a b ha hr
  have hCoeff (x : A) : E₀ (Ideal.Quotient.mk _ (Polynomial.C x)) = algebraMap A B x := by
    let S := Localization.Away a
    let H : Subalgebra A S := seamPairAdjoin a b
    let k : B ≃ₐ[A] H := seamPairChartToAdjoin a b
    apply k.injective
    apply Subtype.ext
    have hC : seamEval a b (Polynomial.C x) = algebraMap A (Localization.Away a) x :=
      Polynomial.aeval_C _ x
    have hkH : k (algebraMap A B x) = algebraMap A H x := k.commutes x
    have hK : (k (algebraMap A B x) : S) = algebraMap A S x :=
      congrArg (fun z : H => (z : S)) hkH
    exact (seamPairQuotientNativeEquiv_mk_val a b ha hr (Polynomial.C x)).trans
      (hC.trans hK.symm)
  have hbJ : b ∈ J := s.property.1
  obtain ⟨E,hBase,hX⟩ :=
    nativeExceptionalChart_polynomial_of_presentation J t a b rfl hbJ E₀ hCoeff
  have hRatio : E₀ (Ideal.Quotient.mk _ (Polynomial.X : A[X])) = reesChartRatio J t s :=
    seamNativeQuotient_mkX a b ha hb hr
  refine ⟨E,hBase,?_⟩
  exact (congrArg (fun z : B => E (nativeExceptionalChartQuotient J t z)) hRatio).symm.trans hX

end EPIPaperI.CobleSecondBlowupChart
