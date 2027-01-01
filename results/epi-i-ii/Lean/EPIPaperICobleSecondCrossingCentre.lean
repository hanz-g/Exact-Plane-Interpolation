import EPIPaperICobleSecondNativeExceptionalPolynomialActualRatio
import Mathlib.Algebra.Polynomial.Div

/-! The schematic intersection of the two genuine g-chart component
ideals maps to the same affine centre. The quotient sends the original
coefficient ring by its original quotient A → A/I, not another
coordinate section or a chosen isomorphic residue ring. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open BiranII
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

def nativeSecondCrossingCentreRingHom
    (E : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X]) :
    actualReesChart I t →+* A ⧸ I :=
  Polynomial.constantCoeff.comp (E.toRingHom.comp (nativeExceptionalChartQuotient I t))

theorem nativeSecondCrossingCentreRingHom_ker
    (E : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X])
    (hX : E (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) = Polynomial.X) :
    (nativeSecondCrossingCentreRingHom I t E).ker =
      (nativeExceptionalIdeal I t) ⊔ Ideal.span (Set.singleton (reesChartRatio I t s)) := by
  let B := actualReesChart I t
  let K := nativeExceptionalIdeal I t
  let y : B := reesChartRatio I t s
  let J : Ideal B := Ideal.span (Set.singleton y)
  let q : B →+* nativeExceptionalChartRing I t := nativeExceptionalChartQuotient I t
  let Q : B →+* (A ⧸ I)[X] := E.toRingHom.comp q
  let R : B →+* A ⧸ I := nativeSecondCrossingCentreRingHom I t E
  have hy : Q y = Polynomial.X := hX
  have hQsurj : Function.Surjective Q := E.surjective.comp Ideal.Quotient.mk_surjective
  have hQker (z : B) : Q z = 0 ↔ z ∈ K := by
    constructor
    · intro hz
      exact Ideal.Quotient.eq_zero_iff_mem.mp (E.injective (hz.trans (map_zero E).symm))
    · intro hz
      exact (congrArg E (Ideal.Quotient.eq_zero_iff_mem.mpr hz)).trans (map_zero E)
  change R.ker = K ⊔ J
  apply le_antisymm
  · intro z hz
    have hz₀ : (Q z).coeff 0 = 0 := hz
    obtain ⟨p,hp⟩ := Polynomial.X_dvd_iff.mpr hz₀
    obtain ⟨v,hv⟩ := hQsurj p
    have hmul : Q (y * v) = Q z :=
      (map_mul Q y v).trans ((congrArg₂ (fun x w : (A ⧸ I)[X] => x * w) hy hv).trans hp.symm)
    have hdiff : Q (z - y * v) = 0 :=
      (map_sub Q z (y * v)).trans ((congrArg (fun x => Q z - x) hmul).trans (sub_self _))
    have hK : z - y * v ∈ K := (hQker _).mp hdiff
    have hJ : y * v ∈ J := Ideal.mem_span_singleton.mpr ⟨v,rfl⟩
    have hSum : z - y * v + y * v ∈ K ⊔ J :=
      (K ⊔ J).add_mem (Ideal.mem_sup_left hK) (Ideal.mem_sup_right hJ)
    exact (sub_add_cancel z (y * v)) ▸ hSum
  · apply sup_le
    · intro z hz
      change Polynomial.constantCoeff (Q z) = 0
      exact (congrArg Polynomial.constantCoeff ((hQker z).mpr hz)).trans (map_zero _)
    · apply Ideal.span_le.mpr
      intro z hz
      have hz' : z = y := Set.mem_singleton_iff.mp hz
      have hRy : R y = 0 :=
        (congrArg (Polynomial.constantCoeff (R := A ⧸ I)) hy).trans Polynomial.coeff_X_zero
      exact (congrArg R hz').trans hRy

theorem nativeSecondCrossing_quotient_overCentre
    (E : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X])
    (hBase : ∀ c : A ⧸ I, E (nativeExceptionalChartBase I t c) = Polynomial.C c)
    (hX : E (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) = Polynomial.X) :
    let B := actualReesChart I t
    let J := (nativeExceptionalIdeal I t) ⊔ Ideal.span (Set.singleton (reesChartRatio I t s))
    ∃ F : B ⧸ J ≃+* A ⧸ I,
      ∀ c : A, F (Ideal.Quotient.mk J (algebraMap A B c)) = Ideal.Quotient.mk I c := by
  let B := actualReesChart I t
  let J := (nativeExceptionalIdeal I t) ⊔ Ideal.span (Set.singleton (reesChartRatio I t s))
  let R : B →+* A ⧸ I := nativeSecondCrossingCentreRingHom I t E
  let qB := nativeExceptionalChartQuotient I t
  have hRsurj : Function.Surjective R :=
    Polynomial.constantCoeff_surjective.comp (E.surjective.comp Ideal.Quotient.mk_surjective)
  have hJ : R.ker = J := nativeSecondCrossingCentreRingHom_ker I t s E hX
  let F : B ⧸ J ≃+* A ⧸ I :=
    (Ideal.quotEquivOfEq hJ.symm).trans (R.quotientKerEquivOfSurjective hRsurj)
  have hF (b : B) : F (Ideal.Quotient.mk J b) = R b := by
    simp only [F, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  refine ⟨F, fun c => (hF _).trans ?_⟩
  have hComm : qB (algebraMap A B c) =
      nativeExceptionalChartBase I t (Ideal.Quotient.mk I c) := by
    change (Ideal.Quotient.mk (nativeExceptionalIdeal I t)) (algebraMap A B c) = _
    exact RingHom.congr_fun (Ideal.quotientMap_comp_mk
      (Ideal.map_le_iff_le_comap.mp (actualReesChart_ideal_principal I t).le)).symm c
  change Polynomial.constantCoeff (E (qB (algebraMap A B c))) = Ideal.Quotient.mk I c
  exact (congrArg (fun z => Polynomial.constantCoeff (E z)) hComm).trans
    ((congrArg (Polynomial.constantCoeff (R := A ⧸ I)) (hBase _)).trans
      (Polynomial.coeff_C_zero))

end EPIPaperI.CobleSecondBlowupChart
