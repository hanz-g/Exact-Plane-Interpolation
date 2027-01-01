import EPIPaperICobleSecondNativeExceptionalQuotient

/-! Both reduced overlap legs use the same literal coefficient arrow
from A/I; once the two true charts read the native ratios as X, the
restrictions read literally the same constants and reciprocal variables. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open BiranII
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

theorem nativeExceptionalOverlap_centre_coeff :
    (nativeExceptionalOverlapLeft I t s).comp (nativeExceptionalChartBase I t) =
      (nativeExceptionalOverlapRight I t s).comp (nativeExceptionalChartBase I s) := by
  let L := reesOverlapLeftRing I t s
  let R := cobleSecondNativeOverlapRight I t s
  let l := nativeExceptionalOverlapLeft I t s
  let r := nativeExceptionalOverlapRight I t s
  let q := Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s)
  let qt := nativeExceptionalChartQuotient I t
  let qs := nativeExceptionalChartQuotient I s
  let ct := nativeExceptionalChartBase I t
  let cs := nativeExceptionalChartBase I s
  apply RingHom.ext
  intro c
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) c
  change l (ct (Ideal.Quotient.mk I x)) = r (cs (Ideal.Quotient.mk I x))
  have ht : ct (Ideal.Quotient.mk I x) = qt (algebraMap A (actualReesChart I t) x) :=
    Ideal.quotientMap_mk
  have hs : cs (Ideal.Quotient.mk I x) = qs (algebraMap A (actualReesChart I s) x) :=
    Ideal.quotientMap_mk
  have hL (b : actualReesChart I t) : l (qt b) = q (L b) := Ideal.quotientMap_mk
  have hR (b : actualReesChart I s) : r (qs b) = q (R b) := Ideal.quotientMap_mk
  have hSame : L (algebraMap A (actualReesChart I t) x) =
      R (algebraMap A (actualReesChart I s) x) :=
    RingHom.congr_fun (nativeOverlapCoeff_comp I t s) x
  exact (congrArg l ht).trans ((hL _).trans ((congrArg q hSame).trans
    ((hR _).symm.trans (congrArg r hs).symm)))

theorem nativeExceptionalOverlap_constants_and_reciprocal_X
    (e : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X])
    (f : nativeExceptionalChartRing I s ≃+* (A ⧸ I)[X])
    (he : ∀ c : A ⧸ I, e (nativeExceptionalChartBase I t c) = Polynomial.C c)
    (hf : ∀ c : A ⧸ I, f (nativeExceptionalChartBase I s c) = Polynomial.C c)
    (heX : e (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) = Polynomial.X)
    (hfX : f (nativeExceptionalChartQuotient I s (reesChartRatio I s t)) = Polynomial.X) :
    (∀ c : A ⧸ I,
      nativeExceptionalOverlapLeft I t s (e.symm (Polynomial.C c)) =
        nativeExceptionalOverlapRight I t s (f.symm (Polynomial.C c))) ∧
    nativeExceptionalOverlapLeft I t s (e.symm Polynomial.X) *
      nativeExceptionalOverlapRight I t s (f.symm Polynomial.X) = 1 := by
  let l := nativeExceptionalOverlapLeft I t s
  let r := nativeExceptionalOverlapRight I t s
  refine ⟨?_, ?_⟩
  · intro c
    have hl : e.symm (Polynomial.C c) = nativeExceptionalChartBase I t c :=
      (congrArg (fun z : (A ⧸ I)[X] => e.symm z) (he c)).symm.trans
        (e.symm_apply_apply _)
    have hr : f.symm (Polynomial.C c) = nativeExceptionalChartBase I s c :=
      (congrArg (fun z : (A ⧸ I)[X] => f.symm z) (hf c)).symm.trans
        (f.symm_apply_apply _)
    exact (congrArg l hl).trans ((RingHom.congr_fun (nativeExceptionalOverlap_centre_coeff I t s) c).trans
      (congrArg r hr).symm)
  · have hl : e.symm Polynomial.X = nativeExceptionalChartQuotient I t (reesChartRatio I t s) :=
      (congrArg (fun z : (A ⧸ I)[X] => e.symm z) heX).symm.trans (e.symm_apply_apply _)
    have hr : f.symm Polynomial.X = nativeExceptionalChartQuotient I s (reesChartRatio I s t) :=
      (congrArg (fun z : (A ⧸ I)[X] => f.symm z) hfX).symm.trans (f.symm_apply_apply _)
    have hY :
        l (e.symm Polynomial.X) * r (f.symm Polynomial.X) =
          l (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) *
            r (nativeExceptionalChartQuotient I s (reesChartRatio I s t)) :=
      congrArg₂ (fun x y => x*y) (congrArg l hl) (congrArg r hr)
    exact hY.trans (nativeExceptionalOverlap_quotient_ratios_mul I t s)

end EPIPaperI.CobleSecondBlowupChart
