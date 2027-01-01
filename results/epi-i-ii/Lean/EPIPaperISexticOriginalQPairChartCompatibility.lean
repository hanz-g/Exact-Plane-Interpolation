import EPIPaperISexticOriginalQPairOrdinaryCompatibility

/-! The common ordinary overlap map lands in the actual source degree-zero
product chart. Use the genuine degree-one target localization and its
universal property, rather than introducing a replacement overlap ring. -/
noncomputable section

namespace EPIPaperISexticProj
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev literalQPairLocalizationElem (i j : Fin 3) : LiteralSexticNamedTargetChart K i :=
  Away.isLocalizationElem (literalQDen_grade K i) (literalQDen_grade K j)

theorem literalQPairLocalizationElem_ratio (i j : Fin 3) :
    literalSexticGradedChartQuotient K i (literalTargetRatio K i j) =
      literalQPairLocalizationElem K i j := by
  simp only [literalSexticGradedChartQuotient, literalTargetRatio, Away.map_mk,
    literalQPairLocalizationElem, Away.isLocalizationElem, pow_one]

private theorem literalQPairLocalization (i j : Fin 3) :
    let _ : Algebra (LiteralSexticNamedTargetChart K i) (LiteralQPairChart K i j) :=
      (literalQuotientTargetOverlapLeft K i j).toAlgebra
    IsLocalization.Away (literalQPairLocalizationElem K i j) (LiteralQPairChart K i j) :=
  Away.isLocalization_mul (literalQDen_grade K i) (literalQDen_grade K j)
    (show literalQPairDen K i j = literalQDen K i * literalQDen K j from rfl) Nat.one_ne_zero

private abbrev literalQPairLeftSource (i j : Fin 3) :
    LiteralSexticNamedTargetChart K i →+* LiteralFormPairChart K i j :=
  (literalSourceOverlapLeft K i j).comp (literalSexticQuotientChartPullback K i)

theorem literalQuotientPairLeft_unit (i j : Fin 3) :
    IsUnit (literalQPairLeftSource K i j (literalQPairLocalizationElem K i j)) := by
  change IsUnit (literalSourceOverlapLeft K i j
    (literalSexticQuotientChartPullback K i (literalQPairLocalizationElem K i j)))
  have h := RingHom.congr_fun (literalSexticQuotientChartPullback_comp K i) (literalTargetRatio K i j)
  change literalSexticQuotientChartPullback K i
    (literalSexticGradedChartQuotient K i (literalTargetRatio K i j)) =
      literalPullback K i (literalTargetRatio K i j) at h
  rw [← literalQPairLocalizationElem_ratio K i j, h, literalPullback_ratio_exact]
  refine isUnit_iff_exists_inv.mpr ⟨literalSourceOverlapRight K i j (formRatio K j i), ?_⟩
  calc
    _ = literalSourceOverlapRight K i j (formRatio K j j) :=
      literalSourceOverlap_ratio_transition K i j j
    _ = 1 := by rw [formRatio_self, map_one]

def literalQuotientPairPullback (i j : Fin 3) :
    LiteralQPairChart K i j →+* LiteralFormPairChart K i j := by
  let _ : Algebra (LiteralSexticNamedTargetChart K i) (LiteralQPairChart K i j) :=
    (literalQuotientTargetOverlapLeft K i j).toAlgebra
  let _ : IsLocalization.Away (literalQPairLocalizationElem K i j) (LiteralQPairChart K i j) :=
    literalQPairLocalization K i j
  exact IsLocalization.Away.lift (literalQPairLocalizationElem K i j)
    (literalQuotientPairLeft_unit K i j)

theorem literalQuotientPairPullback_left (i j : Fin 3) :
    (literalQuotientPairPullback K i j).comp (literalQuotientTargetOverlapLeft K i j) =
      (literalSourceOverlapLeft K i j).comp (literalSexticQuotientChartPullback K i) := by
  let _ : Algebra (LiteralSexticNamedTargetChart K i) (LiteralQPairChart K i j) :=
    (literalQuotientTargetOverlapLeft K i j).toAlgebra
  let _ : IsLocalization.Away (literalQPairLocalizationElem K i j) (LiteralQPairChart K i j) :=
    literalQPairLocalization K i j
  apply RingHom.ext
  intro x
  change literalQuotientPairPullback K i j
      (algebraMap (LiteralSexticNamedTargetChart K i) (LiteralQPairChart K i j) x) =
    literalQPairLeftSource K i j x
  unfold literalQuotientPairPullback
  exact IsLocalization.Away.lift_eq (literalQPairLocalizationElem K i j)
    (literalQuotientPairLeft_unit K i j) x

theorem literalQuotientPairPullback_value (i j : Fin 3) :
    (algebraMap (LiteralFormPairChart K i j) (LiteralFormPairOrd K i j)).comp
      (literalQuotientPairPullback K i j) = literalQuotientPairOrdinaryLift K i j := by
  let _ : Algebra (LiteralSexticNamedTargetChart K i) (LiteralQPairChart K i j) :=
    (literalQuotientTargetOverlapLeft K i j).toAlgebra
  let _ : IsLocalization.Away (literalQPairLocalizationElem K i j) (LiteralQPairChart K i j) :=
    literalQPairLocalization K i j
  apply IsLocalization.ringHom_ext (Submonoid.powers (literalQPairLocalizationElem K i j))
  apply RingHom.ext
  intro x
  change (literalQuotientPairPullback K i j (literalQuotientTargetOverlapLeft K i j x)).val =
    literalQuotientPairOrdinaryLift K i j (literalQuotientTargetOverlapLeft K i j x)
  exact (congrArg (fun z : LiteralFormPairChart K i j => z.val)
    (RingHom.congr_fun (literalQuotientPairPullback_left K i j) x)).trans
      (literalQuotientPairOverlap_left_value K i j x)

theorem literalQuotientPairPullback_right (i j : Fin 3) :
    (literalQuotientPairPullback K i j).comp (literalQuotientTargetOverlapRight K i j) =
      (literalSourceOverlapRight K i j).comp (literalSexticQuotientChartPullback K j) := by
  apply RingHom.ext
  intro x
  apply HomogeneousLocalization.val_injective
  exact (RingHom.congr_fun (literalQuotientPairPullback_value K i j)
    (literalQuotientTargetOverlapRight K i j x)).trans (literalQuotientPairOverlap_right_value K i j x).symm

end EPIPaperISexticProj
