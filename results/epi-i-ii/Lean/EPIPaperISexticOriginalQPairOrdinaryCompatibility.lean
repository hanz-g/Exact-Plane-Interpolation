import EPIPaperISexticOriginalBCQuotientChartFactor
import EPIPaperISexticOriginalFormPairOverlap

/-! Both actual quotient-chart restrictions have the same value on the
original overlap. The common denominator is the literal product of
the original sextic forms; no source restriction is assumed injective. -/
noncomputable section

namespace EPIPaperISexticProj
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev literalQDen (i : Fin 3) : SexticLiteralQuot K :=
  literalSexticGradedQuotientHom K (planeY K i)

theorem literalQDen_grade (i : Fin 3) :
    literalQDen K i ∈ literalSexticQuotientPiece K 1 :=
  (literalSexticGradedQuotientHom K).map_mem (planeY_grade K i)

abbrev literalQPairDen (i j : Fin 3) : SexticLiteralQuot K :=
  literalQDen K i * literalQDen K j

abbrev LiteralQPairChart (i j : Fin 3) :=
  Away (literalSexticQuotientPiece K) (literalQPairDen K i j)

abbrev LiteralFormPairOrd (i j : Fin 3) :=
  Localization.Away (literalFormPairDen K i j)

def literalQuotientTargetOverlapLeft (i j : Fin 3) :
    LiteralSexticNamedTargetChart K i →+* LiteralQPairChart K i j :=
  awayMap (literalSexticQuotientPiece K) (literalQDen_grade K j)
    (show literalQPairDen K i j = literalQDen K i * literalQDen K j from rfl)

def literalQuotientTargetOverlapRight (i j : Fin 3) :
    LiteralSexticNamedTargetChart K j →+* LiteralQPairChart K i j :=
  awayMap (literalSexticQuotientPiece K) (literalQDen_grade K i)
    (show literalQPairDen K i j = literalQDen K j * literalQDen K i from mul_comm _ _)

def literalQuotientPairOrdinarySubstitution (i j : Fin 3) :
    SexticLiteralQuot K →+* LiteralFormPairOrd K i j :=
  (algebraMap (Poly K) (LiteralFormPairOrd K i j)).comp (literalSexticQuotientIntoBinary K)

theorem literalQuotientPairOrdinarySubstitution_comp (i j : Fin 3) :
    (literalQuotientPairOrdinarySubstitution K i j).comp
      (literalSexticGradedQuotientHom K).toRingHom =
    (algebraMap (Poly K) (LiteralFormPairOrd K i j)).comp (literalSexticSubstitution K) := by
  apply RingHom.ext
  intro p
  change algebraMap (Poly K) (LiteralFormPairOrd K i j)
      (literalSexticQuotientIntoBinary K (literalSexticProjectiveQuotient K p)) =
    algebraMap (Poly K) (LiteralFormPairOrd K i j) (literalSexticSubstitution K p)
  exact congrArg (algebraMap (Poly K) (LiteralFormPairOrd K i j))
    (literalSexticQuotientIntoBinary_mk K p)

theorem literalQuotientPairOrdinarySubstitution_Y (i j k : Fin 3) :
    literalQuotientPairOrdinarySubstitution K i j (literalQDen K k) =
      algebraMap (Poly K) (LiteralFormPairOrd K i j) (forms K k) :=
  (RingHom.congr_fun (literalQuotientPairOrdinarySubstitution_comp K i j) (planeY K k)).trans
    (congrArg (algebraMap (Poly K) (LiteralFormPairOrd K i j)) (literalSexticSubstitution_Y K k))

theorem literalQuotientPairOrdinarySubstitution_unit (i j : Fin 3) :
    IsUnit (literalQuotientPairOrdinarySubstitution K i j (literalQPairDen K i j)) := by
  change IsUnit (literalQuotientPairOrdinarySubstitution K i j (literalQDen K i * literalQDen K j))
  rw [map_mul, literalQuotientPairOrdinarySubstitution_Y K i j i,
    literalQuotientPairOrdinarySubstitution_Y K i j j, ← map_mul]
  exact IsLocalization.Away.algebraMap_isUnit (literalFormPairDen K i j)

def literalQuotientPairOrdinaryLift (i j : Fin 3) :
    LiteralQPairChart K i j →+* LiteralFormPairOrd K i j :=
  Away.lift (literalSexticQuotientPiece K) (literalQuotientPairOrdinarySubstitution K i j)
    (literalQuotientPairOrdinarySubstitution_unit K i j)

private theorem sourcePairFormUnit {i j k l : Fin 3}
    (h : literalFormPairDen K i j = forms K k * forms K l) :
    IsUnit (algebraMap (Poly K) (LiteralFormPairOrd K i j) (forms K k)) :=
  isUnit_of_dvd_unit (map_dvd (algebraMap (Poly K) (LiteralFormPairOrd K i j)) ⟨forms K l, h⟩)
    (IsLocalization.Away.algebraMap_isUnit (literalFormPairDen K i j))

private def sourcePairOrdinaryRestriction {i j k l : Fin 3}
    (h : literalFormPairDen K i j = forms K k * forms K l) :
    LiteralFormOrd K k →+* LiteralFormPairOrd K i j :=
  Localization.awayLift (algebraMap (Poly K) (LiteralFormPairOrd K i j)) (forms K k)
    (sourcePairFormUnit K h)

private theorem targetPairSlotUnit {i j k l : Fin 3}
    (h : literalFormPairDen K i j = forms K k * forms K l) :
    IsUnit (literalQuotientPairOrdinarySubstitution K i j (literalQDen K k)) := by
  rw [literalQuotientPairOrdinarySubstitution_Y]
  exact sourcePairFormUnit K h

private theorem sourcePairOrdinaryRestriction_comp {i j k l : Fin 3}
    (h : literalFormPairDen K i j = forms K k * forms K l) :
    (sourcePairOrdinaryRestriction K h).comp (literalSexticOrdinarySubstitution K k) =
      (literalQuotientPairOrdinarySubstitution K i j).comp
        (literalSexticGradedQuotientHom K).toRingHom := by
  apply RingHom.ext
  intro p
  let z : Poly K := literalSexticSubstitution K p
  let α : Poly K →+* LiteralFormPairOrd K i j :=
    algebraMap (Poly K) (LiteralFormPairOrd K i j)
  have hleft : sourcePairOrdinaryRestriction K h
      (algebraMap (Poly K) (LiteralFormOrd K k) z) = α z :=
    IsLocalization.Away.lift_eq (forms K k) (sourcePairFormUnit K h) z
  have hright : literalQuotientPairOrdinarySubstitution K i j
      (literalSexticGradedQuotientHom K p) = α z :=
    RingHom.congr_fun (literalQuotientPairOrdinarySubstitution_comp K i j) p
  change sourcePairOrdinaryRestriction K h
      (algebraMap (Poly K) (LiteralFormOrd K k) z) =
    literalQuotientPairOrdinarySubstitution K i j (literalSexticGradedQuotientHom K p)
  exact hleft.trans hright.symm

private theorem planePairLift_congr {i j k : Fin 3}
    {φ ψ : SexticPlanePoly K →+* LiteralFormPairOrd K i j} (h : φ = ψ)
    (hφ : IsUnit (φ (planeY K k))) (hψ : IsUnit (ψ (planeY K k))) :
    Away.lift (planeGrade K) φ hφ = Away.lift (planeGrade K) ψ hψ := by
  subst ψ
  rfl

private theorem sourcePairOrdinaryRestriction_lift {i j k l : Fin 3}
    (h : literalFormPairDen K i j = forms K k * forms K l) :
    (sourcePairOrdinaryRestriction K h).comp (literalSexticOrdinaryChartLift K k) =
      (Away.lift (literalSexticQuotientPiece K) (literalQuotientPairOrdinarySubstitution K i j)
        (targetPairSlotUnit K h)).comp (literalSexticGradedChartQuotient K k) := by
  let ρ := sourcePairOrdinaryRestriction K h
  let φ := literalSexticOrdinarySubstitution K k
  let ψ := literalQuotientPairOrdinarySubstitution K i j
  let q := literalSexticGradedQuotientHom K
  have hφ : IsUnit ((ρ.comp φ) (planeY K k)) := (literalSexticOrdinarySubstitution_unit K k).map ρ
  have hψ : IsUnit ((ψ.comp q.toRingHom) (planeY K k)) := targetPairSlotUnit K h
  calc
    _ = Away.lift (planeGrade K) (ρ.comp φ) hφ :=
      RingHom.comp_homogeneousLocalizationAwayLift ρ φ (literalSexticOrdinarySubstitution_unit K k)
    _ = Away.lift (planeGrade K) (ψ.comp q.toRingHom) hψ :=
      planePairLift_congr K (sourcePairOrdinaryRestriction_comp K h) hφ hψ
    _ = _ := (Away.lift_comp_map ψ q (targetPairSlotUnit K h)).symm

private theorem sourcePairSlot_value {i j k l : Fin 3}
    (h : literalFormPairDen K i j = forms K k * forms K l)
    (hQ : literalQPairDen K i j = literalQDen K k * literalQDen K l)
    (x : LiteralSexticNamedTargetChart K k) :
    (awayMap (grade K) (forms_grade K l) h (literalSexticQuotientChartPullback K k x)).val =
      literalQuotientPairOrdinaryLift K i j
        (awayMap (literalSexticQuotientPiece K) (literalQDen_grade K l) hQ x) := by
  obtain ⟨y, rfl⟩ := literalSexticGradedChartQuotient_surjective K k x
  have hread : literalSexticQuotientChartPullback K k (literalSexticGradedChartQuotient K k y) =
      literalPullback K k y :=
    RingHom.congr_fun (literalSexticQuotientChartPullback_comp K k) y
  rw [hread]
  calc
    _ = sourcePairOrdinaryRestriction K h (literalFormValue K k (literalPullback K k y)) :=
      HomogeneousLocalization.val_awayMap (grade K) (forms_grade K l) h (literalPullback K k y)
    _ = sourcePairOrdinaryRestriction K h (literalSexticOrdinaryChartLift K k y) :=
      congrArg (sourcePairOrdinaryRestriction K h)
        (RingHom.congr_fun (literalSexticOrdinaryChartLift_eq K k) y)
    _ = Away.lift (literalSexticQuotientPiece K) (literalQuotientPairOrdinarySubstitution K i j)
        (targetPairSlotUnit K h) (literalSexticGradedChartQuotient K k y) :=
      RingHom.congr_fun (sourcePairOrdinaryRestriction_lift K h) y
    _ = _ := (RingHom.congr_fun
      (Away.lift_comp_awayMap (literalQuotientPairOrdinarySubstitution K i j)
        (literalQDen_grade K l) hQ (literalQuotientPairOrdinarySubstitution_unit K i j)
        (targetPairSlotUnit K h)) (literalSexticGradedChartQuotient K k y)).symm

theorem literalQuotientPairOverlap_left_value (i j : Fin 3)
    (x : LiteralSexticNamedTargetChart K i) :
    (literalSourceOverlapLeft K i j (literalSexticQuotientChartPullback K i x)).val =
      literalQuotientPairOrdinaryLift K i j (literalQuotientTargetOverlapLeft K i j x) :=
  sourcePairSlot_value K
    (show literalFormPairDen K i j = forms K i * forms K j from rfl)
    (show literalQPairDen K i j = literalQDen K i * literalQDen K j from rfl) x

theorem literalQuotientPairOverlap_right_value (i j : Fin 3)
    (x : LiteralSexticNamedTargetChart K j) :
    (literalSourceOverlapRight K i j (literalSexticQuotientChartPullback K j x)).val =
      literalQuotientPairOrdinaryLift K i j (literalQuotientTargetOverlapRight K i j x) :=
  sourcePairSlot_value K
    (show literalFormPairDen K i j = forms K j * forms K i from mul_comm _ _)
    (show literalQPairDen K i j = literalQDen K j * literalQDen K i from mul_comm _ _) x

end EPIPaperISexticProj
