import EPIPaperICobleSecondBlowupNativeChartQuotient
import EPIPaperICobleSecondBlowupNativeOverlap

/-! Glue the quotient generators, and not merely their coefficient rings,
to the existing native degree-one ratio of the second blow-up. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open BiranII HomogeneousLocalization Polynomial
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] [IsDomain A]

abbrev seamPairFirstIndex (a b : A) (ha : a ≠ 0) : actualReesIndex (seamPairIdeal a b) :=
  ⟨a,Ideal.subset_span (Set.mem_insert _ _),ha⟩

abbrev seamPairSecondIndex (a b : A) (hb : b ≠ 0) : actualReesIndex (seamPairIdeal a b) :=
  ⟨b,Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b)),hb⟩

theorem seamNativeQuotient_mkX (a b : A) (ha : a ≠ 0) (hb : b ≠ 0)
    (hreg : ∀ x : A, b*x ∈ Ideal.span (Set.singleton a) → x ∈ Ideal.span (Set.singleton a)) :
    seamPairQuotientNativeEquiv a b ha hreg (Ideal.Quotient.mk _ (X : A[X])) =
      (reesChartRatio (seamPairIdeal a b) (seamPairFirstIndex a b ha)
        (seamPairSecondIndex a b hb) : seamPairNativeChart a b) := by
  let k := seamPairChartToAdjoin a b
  let F : seamPairNativeChart a b →ₐ[A] Localization.Away a := (seamPairAdjoin a b).val.comp k.toAlgHom
  have hF : Function.Injective F := Subtype.val_injective.comp k.injective
  apply hF
  have hm : F (seamPairQuotientNativeEquiv a b ha hreg (Ideal.Quotient.mk _ (X : A[X]))) =
      (TauCeti.Localization.divBy b a : Localization.Away a) :=
    (seamPairQuotientNativeEquiv_mk_val a b ha hreg (X : A[X])).trans
      (Polynomial.aeval_X _)
  have hr : F (reesChartRatio (seamPairIdeal a b) (seamPairFirstIndex a b ha)
      (seamPairSecondIndex a b hb)) = (TauCeti.Localization.divBy b a : Localization.Away a) :=
    reesActualChart_ratio_value (seamPairIdeal a b) (seamPairFirstIndex a b ha) (seamPairSecondIndex a b hb)
  exact hm.trans hr.symm

theorem seamNativeQuotient_X_on_native_overlap (a b : A) (ha : a ≠ 0) (hb : b ≠ 0)
    (hreg : ∀ x : A, b*x ∈ Ideal.span (Set.singleton a) → x ∈ Ideal.span (Set.singleton a)) :
    let J := seamPairIdeal a b
    let t := seamPairFirstIndex a b ha
    let v := seamPairSecondIndex a b hb
    reesOverlapLeftRing J t v
       (seamPairQuotientNativeEquiv a b ha hreg (Ideal.Quotient.mk _ (X : A[X]))) *
      cobleSecondNativeOverlapRight J t v (reesChartRatio J v t) = 1 := by
  change reesOverlapLeftRing (seamPairIdeal a b) (seamPairFirstIndex a b ha) (seamPairSecondIndex a b hb)
    (seamPairQuotientNativeEquiv a b ha hreg (Ideal.Quotient.mk _ (X : A[X]))) *
      _ = 1
  rw [seamNativeQuotient_mkX a b ha hb hreg]
  exact cobleSecondNativeOverlap_ratios_mul (seamPairIdeal a b) (seamPairFirstIndex a b ha)
    (seamPairSecondIndex a b hb)

end EPIPaperI.CobleSecondBlowupChart
