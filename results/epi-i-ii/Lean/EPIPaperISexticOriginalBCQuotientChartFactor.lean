import EPIPaperISexticOriginalBCOrdinaryChartLift
import EPIPaperISexticOriginalQuotientGradedInstance

/-! The actual B and C source chart arrows factor through the same original T/J.
This is indexed uniformly in the original three forms, before overlap gluing. -/
noncomputable section

namespace EPIPaperISexticProj
open HomogeneousLocalization AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

def literalSexticQuotientIntoBinary : SexticLiteralQuot K →+* Poly K :=
  RingHom.kerLift (literalSexticSubstitution K)

theorem literalSexticQuotientIntoBinary_injective :
    Function.Injective (literalSexticQuotientIntoBinary K) :=
  RingHom.kerLift_injective (literalSexticSubstitution K)

theorem literalSexticQuotientIntoBinary_mk (p : SexticPlanePoly K) :
    literalSexticQuotientIntoBinary K (literalSexticProjectiveQuotient K p) =
      literalSexticSubstitution K p :=
  RingHom.kerLift_mk (literalSexticSubstitution K) p

abbrev LiteralSexticNamedTargetChart (i : Fin 3) :=
  Away (literalSexticQuotientPiece K) (literalSexticGradedQuotientHom K (planeY K i))

def literalSexticGradedChartQuotient (i : Fin 3) :
    PlaneChart K i →+* LiteralSexticNamedTargetChart K i :=
  Away.map (literalSexticGradedQuotientHom K) (planeY K i)

theorem literalSexticGradedChartQuotient_surjective (i : Fin 3) :
    Function.Surjective (literalSexticGradedChartQuotient K i) :=
  Away.map_surjective (literalSexticGradedQuotientHom_surjective K) (planeY_grade K i)

private def literalQuotientFormOrd (i : Fin 3) : SexticLiteralQuot K →+* LiteralFormOrd K i :=
  (algebraMap (Poly K) (LiteralFormOrd K i)).comp (literalSexticQuotientIntoBinary K)

private theorem literalQuotientFormOrd_unit (i : Fin 3) :
    IsUnit (literalQuotientFormOrd K i (literalSexticGradedQuotientHom K (planeY K i))) := by
  change IsUnit (algebraMap (Poly K) (LiteralFormOrd K i)
    (literalSexticQuotientIntoBinary K (literalSexticProjectiveQuotient K (planeY K i))))
  rw [literalSexticQuotientIntoBinary_mk, literalSexticSubstitution_Y K i]
  exact IsLocalization.map_units (LiteralFormOrd K i)
    (⟨forms K i, ⟨1, pow_one _⟩⟩ : Submonoid.powers (forms K i))

def literalSexticQuotientChartOrdinary (i : Fin 3) :
    LiteralSexticNamedTargetChart K i →+* LiteralFormOrd K i :=
  Away.lift (literalSexticQuotientPiece K) (literalQuotientFormOrd K i)
    (literalQuotientFormOrd_unit K i)

private theorem awayLift_same (i : Fin 3)
    {φ ψ : SexticPlanePoly K →+* LiteralFormOrd K i}
    (h : φ = ψ) (hφ : IsUnit (φ (planeY K i))) (hψ : IsUnit (ψ (planeY K i))) :
    Away.lift (planeGrade K) φ hφ = Away.lift (planeGrade K) ψ hψ := by
  subst ψ
  rfl

theorem literalSexticQuotientChartOrdinary_comp (i : Fin 3) :
    (literalSexticQuotientChartOrdinary K i).comp (literalSexticGradedChartQuotient K i) =
      (literalFormValue K i).comp (literalPullback K i) := by
  have h : (literalQuotientFormOrd K i).comp (literalSexticGradedQuotientHom K).toRingHom =
      literalSexticOrdinarySubstitution K i := by
    apply RingHom.ext
    intro p
    change algebraMap (Poly K) (LiteralFormOrd K i)
        (literalSexticQuotientIntoBinary K (literalSexticProjectiveQuotient K p)) =
      algebraMap (Poly K) (LiteralFormOrd K i) (literalSexticSubstitution K p)
    rw [literalSexticQuotientIntoBinary_mk]
  have hU : IsUnit (((literalQuotientFormOrd K i).comp
      (literalSexticGradedQuotientHom K).toRingHom) (planeY K i)) :=
    literalQuotientFormOrd_unit K i
  calc
    _ = Away.lift (planeGrade K)
        ((literalQuotientFormOrd K i).comp (literalSexticGradedQuotientHom K).toRingHom) hU :=
      Away.lift_comp_map (literalQuotientFormOrd K i) (literalSexticGradedQuotientHom K)
        (literalQuotientFormOrd_unit K i)
    _ = literalSexticOrdinaryChartLift K i :=
      awayLift_same K i h hU (literalSexticOrdinarySubstitution_unit K i)
    _ = _ := (literalSexticOrdinaryChartLift_eq K i).symm

private theorem ordinaryRange_le_formRange (i : Fin 3) :
    (literalSexticQuotientChartOrdinary K i).range ≤ (literalFormValue K i).range := by
  rintro z ⟨x, rfl⟩
  obtain ⟨p, rfl⟩ := literalSexticGradedChartQuotient_surjective K i x
  exact ⟨literalPullback K i p, (RingHom.congr_fun (literalSexticQuotientChartOrdinary_comp K i) p).symm⟩

private def formValueRangeIso (i : Fin 3) :
    FormChart K i ≃+* (literalFormValue K i).range := by
  refine RingEquiv.ofBijective (literalFormValue K i).rangeRestrict ⟨?_, ?_⟩
  · intro x y h
    exact HomogeneousLocalization.val_injective _
      (congrArg (fun z : (literalFormValue K i).range => (z : LiteralFormOrd K i)) h)
  · exact (literalFormValue K i).rangeRestrict_surjective

/-- The true chart pullback to the original source chart, not to a
chosen isomorphic affine model. -/
def literalSexticQuotientChartPullback (i : Fin 3) :
    LiteralSexticNamedTargetChart K i →+* FormChart K i :=
  (formValueRangeIso K i).symm.toRingHom.comp
    ((Subring.inclusion (ordinaryRange_le_formRange K i)).comp
      (literalSexticQuotientChartOrdinary K i).rangeRestrict)

theorem literalSexticQuotientChartPullback_comp (i : Fin 3) :
    (literalSexticQuotientChartPullback K i).comp (literalSexticGradedChartQuotient K i) =
      literalPullback K i := by
  apply RingHom.ext
  intro x
  apply (formValueRangeIso K i).injective
  change formValueRangeIso K i ((formValueRangeIso K i).symm
      ((Subring.inclusion (ordinaryRange_le_formRange K i))
        ((literalSexticQuotientChartOrdinary K i).rangeRestrict
          (literalSexticGradedChartQuotient K i x)))) =
    (literalFormValue K i).rangeRestrict (literalPullback K i x)
  rw [RingEquiv.apply_symm_apply]
  exact Subtype.ext (RingHom.congr_fun (literalSexticQuotientChartOrdinary_comp K i) x)

/-- The actual source chart as an arrow into the actual Proj of the same quotient.
A separate overlap theorem is still needed before any global gluing. -/
def literalSexticSourceChartToQuotientProj (i : Fin 3) :
    Spec (CommRingCat.of (FormChart K i)) ⟶ Proj (literalSexticQuotientPiece K) :=
  Spec.map (CommRingCat.ofHom (literalSexticQuotientChartPullback K i)) ≫
    Proj.awayι (literalSexticQuotientPiece K) (literalSexticGradedQuotientHom K (planeY K i))
      ((literalSexticGradedQuotientHom K).map_mem (planeY_grade K i)) Nat.zero_lt_one

theorem literalSexticQuotientChartPullback_Spec (i : Fin 3) :
    Spec.map (CommRingCat.ofHom (literalSexticQuotientChartPullback K i)) ≫
      Spec.map (CommRingCat.ofHom (literalSexticGradedChartQuotient K i)) =
    Spec.map (CommRingCat.ofHom (literalPullback K i)) := by
  have hm := Spec.map_comp (CommRingCat.ofHom (literalSexticGradedChartQuotient K i))
    (CommRingCat.ofHom (literalSexticQuotientChartPullback K i))
  exact hm.symm.trans (congrArg (fun f : PlaneChart K i →+* FormChart K i =>
    Spec.map (CommRingCat.ofHom f)) (literalSexticQuotientChartPullback_comp K i))

end EPIPaperISexticProj
