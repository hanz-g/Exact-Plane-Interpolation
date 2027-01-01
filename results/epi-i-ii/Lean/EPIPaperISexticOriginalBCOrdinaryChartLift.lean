import EPIPaperISexticOriginalY0SubstitutionKernel
import EPIPaperISexticAllChartsFinite
import EPIPaperISexticActualAChart

/-! On the original B and C charts (uniformly in the original index) the
literal normalized pullback is the restriction of the original substitution
in the ordinary localization. This proof uses actual generators, not a
change of chart or a new finite-field calculation. -/
noncomputable section

namespace EPIPaperISexticProj
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev LiteralFormOrd (i : Fin 3) := Localization.Away (forms K i)

abbrev literalFormValue (i : Fin 3) : FormChart K i →+* LiteralFormOrd K i :=
  algebraMap (FormChart K i) (LiteralFormOrd K i)

private abbrev originalSectionValue (i : Fin 3) : Poly K →+* LiteralFormOrd K i :=
  algebraMap (Poly K) (LiteralFormOrd K i)

def literalSexticOrdinarySubstitution (i : Fin 3) :
    MvPolynomial (Fin 3) K →+* LiteralFormOrd K i :=
  (originalSectionValue K i).comp (literalSexticSubstitution K)

theorem literalSexticOrdinarySubstitution_Y (i j : Fin 3) :
    literalSexticOrdinarySubstitution K i (planeY K j) = originalSectionValue K i (forms K j) :=
  congrArg (originalSectionValue K i) (literalSexticSubstitution_Y K j)

theorem literalSexticOrdinarySubstitution_unit (i : Fin 3) :
    IsUnit (literalSexticOrdinarySubstitution K i (planeY K i)) := by
  rw [literalSexticOrdinarySubstitution_Y K i i]
  exact IsLocalization.map_units (LiteralFormOrd K i)
    (⟨forms K i, ⟨1, pow_one _⟩⟩ : Submonoid.powers (forms K i))

def literalSexticOrdinaryChartLift (i : Fin 3) : PlaneChart K i →+* LiteralFormOrd K i :=
  Away.lift (planeGrade K) (literalSexticOrdinarySubstitution K i)
      (literalSexticOrdinarySubstitution_unit K i)

private theorem formRatio_clear_in_ordinary (i j : Fin 3) :
    literalFormValue K i (formRatio K i j) * originalSectionValue K i (forms K i) =
      originalSectionValue K i (forms K j) := by
  rw [formRatio, HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk'_apply]
  have h := IsLocalization.mk'_spec (LiteralFormOrd K i) (forms K j)
    (⟨forms K i ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (forms K i))
  simpa only [pow_one] using h

private theorem literalSexticOrdinaryChartLift_ratio (i j : Fin 3) :
    literalFormValue K i (literalPullback K i (literalTargetRatio K i j)) =
      literalSexticOrdinaryChartLift K i (literalTargetRatio K i j) := by
  apply (literalSexticOrdinarySubstitution_unit K i).mul_right_cancel
  calc
    _ = originalSectionValue K i (forms K j) := by
      rw [literalPullback_ratio_exact, literalSexticOrdinarySubstitution_Y K i i]
      exact formRatio_clear_in_ordinary K i j
    _ = literalSexticOrdinarySubstitution K i (planeY K j) :=
      (literalSexticOrdinarySubstitution_Y K i j).symm
    _ = _ :=
      (away_ratio_mul (planeGrade K) (literalSexticOrdinarySubstitution K i)
        (literalSexticOrdinarySubstitution_unit K i) (a := planeY K j)
        (planeY_grade K i) (by simpa only [one_smul] using planeY_grade K j)).symm

private theorem literalSexticOrdinaryChartLift_coeff (i : Fin 3) (c : K) :
    literalFormValue K i (literalPullback K i (algebraMap K (PlaneChart K i) c)) =
      literalSexticOrdinaryChartLift K i (algebraMap K (PlaneChart K i) c) := by
  have hL : literalFormValue K i (literalPullback K i (algebraMap K (PlaneChart K i) c)) =
      originalSectionValue K i (MvPolynomial.C c) := by
    rw [literalPullback_coeff_exact]
    change (algebraMap K (FormChart K i) c).val = _
    rw [HomogeneousLocalization.val_algebraMap (grade K) (Submonoid.powers (forms K i)),
      IsScalarTower.algebraMap_apply K (Poly K) (LiteralFormOrd K i), MvPolynomial.algebraMap_eq]
  have hR : literalSexticOrdinaryChartLift K i (algebraMap K (PlaneChart K i) c) =
      originalSectionValue K i (MvPolynomial.C c) := by
    change Away.lift (planeGrade K) (literalSexticOrdinarySubstitution K i)
      (literalSexticOrdinarySubstitution_unit K i)
      (algebraMap (MvPolynomial.homogeneousSubmodule (Fin 3) K 0) (PlaneChart K i)
        (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 3) K 0) c)) = _
    rw [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap]
    exact congrArg (originalSectionValue K i) (MvPolynomial.eval₂Hom_C MvPolynomial.C (forms K) c)
  exact hL.trans hR.symm

theorem literalSexticOrdinaryChartLift_eq (i : Fin 3) :
    (literalFormValue K i).comp (literalPullback K i) = literalSexticOrdinaryChartLift K i := by
  let w : MvPolynomial (Fin 3) K →+* PlaneChart K i := (normMap K i).toRingHom
  have h : ((literalFormValue K i).comp (literalPullback K i)).comp w =
      (literalSexticOrdinaryChartLift K i).comp w := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hw : w (MvPolynomial.C c) = algebraMap K (PlaneChart K i) c := by
        change MvPolynomial.aeval (EPIPaperISexticChartNorm.awayXRatio (R := K) i)
          (MvPolynomial.C c) = _
        exact MvPolynomial.aeval_C _ c
      change literalFormValue K i (literalPullback K i (w (MvPolynomial.C c))) =
        literalSexticOrdinaryChartLift K i (w (MvPolynomial.C c))
      rw [hw]
      exact literalSexticOrdinaryChartLift_coeff K i c
    · intro j
      have hw : w (MvPolynomial.X j) = literalTargetRatio K i j := by
        change MvPolynomial.aeval (EPIPaperISexticChartNorm.awayXRatio (R := K) i)
          (MvPolynomial.X j) = _
        exact (MvPolynomial.aeval_X (EPIPaperISexticChartNorm.awayXRatio (R := K) i) j).trans rfl
      change literalFormValue K i (literalPullback K i (w (MvPolynomial.X j))) =
        literalSexticOrdinaryChartLift K i (w (MvPolynomial.X j))
      rw [hw]
      exact literalSexticOrdinaryChartLift_ratio K i j
  apply RingHom.ext
  intro z
  obtain ⟨p, hp⟩ := normMap_surjective K i z
  have hw : w p = z := hp
  rw [← hw]
  exact RingHom.congr_fun h p

end EPIPaperISexticProj
