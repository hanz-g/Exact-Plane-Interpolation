import EPIPaperISexticOriginalCobleOldMarkedUnderlyingRatioPolynomial
import EPIActualAwayQuotientUnitComparison

/-! The actual separator s becomes a unit at the same labelled mark.
Thus the actual native one-mark ratio chart on D(s), after the
radius quotient, is still the polynomial ring in that literal ratio. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIOneMarkedRees BiranII EPIPaperI.CobleSecondBlowupChart
open EPI.ActualAwayQuotientUnitComparison
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped Polynomial
universe u
set_option autoImplicit false
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem old_marked_separator_eval_ne_zero (i : Fin 10) (s : Poly₂ K)
    (hs : IsCoprime (markedIdeal (originalCobleAffineOrderedMark K i)) (Ideal.span (Set.singleton s))) :
    MvPolynomial.eval (markCoordinate (originalCobleAffineOrderedMark K i)) s ≠ 0 := by
  let p := originalCobleAffineOrderedMark K i
  let e := MvPolynomial.eval (markCoordinate p)
  intro hz
  obtain ⟨r,hr,b,hb,he⟩ := Ideal.isCoprime_iff_exists.mp hs
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hb
  have hbz : e b = 0 := by rw [hc,map_mul,hz,zero_mul]
  have hrz : e r = 0 := EPI.MarkedCenter.eval_zero p hr
  have h : e r + e b = 1 := (map_add e r b).symm.trans ((congrArg e he).trans (map_one e))
  rw [hrz,hbz,add_zero] at h
  exact zero_ne_one h

theorem original_old_marked_separator_chart_quotient_polynomial (i : Fin 10) (j : Fin 2) (s : Poly₂ K)
    (hs : IsCoprime (markedIdeal (originalCobleAffineOrderedMark K i)) (Ideal.span (Set.singleton s))) :
    let p := originalCobleAffineOrderedMark K i
    let I := markedIdeal p
    let t := originalOldMarkedNativeIndex K i j
    let u₁ := originalOldMarkedNativeIndex K i (originalOldOtherNativeIndex j)
    let B := actualReesChart I t
    let β := algebraMap (Poly₂ K) B
    let L := Localization.Away (β s)
    let l := algebraMap B L
    let J := (nativeExceptionalIdeal I t).map l
    ∃ E : (L ⧸ J) ≃+* Polynomial K,
      (∀ r : Poly₂ K, E (Ideal.Quotient.mk J (l (β r))) =
        Polynomial.C (MvPolynomial.eval (markCoordinate p) r)) ∧
      E (Ideal.Quotient.mk J (l (reesChartRatio I t u₁))) = Polynomial.X := by
  let p := originalCobleAffineOrderedMark K i
  let I := markedIdeal p
  let t := originalOldMarkedNativeIndex K i j
  let u₁ := originalOldMarkedNativeIndex K i (originalOldOtherNativeIndex j)
  let B := actualReesChart I t
  let P := nativeExceptionalIdeal I t
  let q := Ideal.Quotient.mk P
  let β : Poly₂ K →+* B := algebraMap (Poly₂ K) B
  let L := Localization.Away (β s)
  let l : B →+* L := algebraMap B L
  let J := P.map l
  obtain ⟨E,hC,hX⟩ := original_old_marked_native_chart_polynomial_reads_same_ratio K i j
  have he (r : Poly₂ K) : E (q (β r)) = Polynomial.C (MvPolynomial.eval (markCoordinate p) r) :=
    (congrArg E (show nativeExceptionalChartBase I t (Ideal.Quotient.mk I r) = q (β r)
      from Ideal.quotientMap_mk).symm).trans (hC r)
  have hsE : IsUnit (E (q (β s))) := by
    rw [he]
    exact (isUnit_iff_ne_zero.mpr (old_marked_separator_eval_ne_zero K i s hs)).map Polynomial.C
  have hsQ : IsUnit (q (β s)) :=
    (E.symm_apply_apply (q (β s))) ▸ (hsE.map E.symm.toRingHom)
  let e := actualAwayQuotientEquiv P (β s) hsQ
  refine ⟨e.trans E,fun r => ?_,?_⟩
  · exact (congrArg E (actualAwayQuotientEquiv_coeff P (β s) hsQ (β r))).trans (he r)
  · exact (congrArg E (actualAwayQuotientEquiv_coeff P (β s) hsQ (reesChartRatio I t u₁))).trans hX

end EPIPaperISexticProj.E0AlgebraicSpecialization
