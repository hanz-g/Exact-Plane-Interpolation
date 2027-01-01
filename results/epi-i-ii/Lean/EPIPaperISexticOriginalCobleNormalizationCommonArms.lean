import EPIPaperISexticOriginalCobleNormalizationWholePuncture
import EPIPaperISexticOriginalCobleStrictTransformAChart
import EPIPaperISexticOriginalCobleActualStrictTransformPunctureRange
import EPIPaperISexticOriginalAbsoluteNormalizationALocalizedCartesian

/-! The actual common left and right carriers on the two original covers
for comparing canonical normalization to the actual schematic strict transform.
This module constructs the common arms, not the final gluing. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleStrictTransformRightLeg :
    (originalCobleCurvePuncturedOpen K).toScheme ⟶ OriginalCobleActualStrictTransform K :=
  (originalCoblePuncturedSexticIsoCurveOpen K).inv ≫
    (originalCoblePuncturedSexticToOld K).toImage

theorem originalCobleStrictTransformRightLeg_over_curve :
    originalCobleStrictTransformRightLeg K ≫ originalCobleActualStrictTransformToCurve K =
      (originalCobleCurvePuncturedOpen K).ι := by
  let e := originalCoblePuncturedSexticIsoCurveOpen K
  let d := (originalCoblePuncturedSexticToOld K).toImage
  let h := originalCobleActualStrictTransformToCurve K
  let v := (originalCobleCurvePuncturedOpen K).ι
  change (e.inv ≫ d) ≫ h = v
  have h₁ : d ≫ h = e.hom ≫ v :=
    (originalCobleActualStrictTransformToCurve_on_punctured K).trans
      (originalCoblePuncturedSexticIsoCurveOpen_over_curve K).symm
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun g => e.inv ≫ g) h₁).trans (e.inv_hom_id_assoc v))

theorem originalCobleStrictTransformRightLeg_isOpenImmersion :
    IsOpenImmersion (originalCobleStrictTransformRightLeg K) := by
  let e := originalCoblePuncturedSexticIsoCurveOpen K
  let d := (originalCoblePuncturedSexticToOld K).toImage
  let _ : IsOpenImmersion d := originalCoblePuncturedSexticToActualStrictTransform_isOpenImmersion K
  change IsOpenImmersion (e.inv ≫ d)
  infer_instance

theorem originalCobleNormalizationRightLeg_isOpenImmersion :
    IsOpenImmersion (originalCobleNormalizationRightLeg K) := by
  let n := literalOriginalAbsoluteNormalizationToQ K
  let V := originalCobleCurvePuncturedOpen K
  let a := morphismRestrict n V
  let _ : IsIso a := originalCobleNormalization_puncture_isIso K
  change IsOpenImmersion (inv a ≫ (n ⁻¹ᵁ V).ι)
  infer_instance

attribute [local instance] originalCobleStrictTransformRightLeg_isOpenImmersion
  originalCobleNormalizationRightLeg_isOpenImmersion

theorem originalCobleStrictTransformRightLeg_range :
    (originalCobleStrictTransformRightLeg K).opensRange =
      (originalCobleActualStrictTransformToCurve K) ⁻¹ᵁ originalCobleCurvePuncturedOpen K := by
  let e := originalCoblePuncturedSexticIsoCurveOpen K
  let d := (originalCoblePuncturedSexticToOld K).toImage
  let _ : IsOpenImmersion d := originalCoblePuncturedSexticToActualStrictTransform_isOpenImmersion K
  change (e.inv ≫ d).opensRange = _
  exact (Scheme.Hom.opensRange_comp_of_isIso e.inv d).trans
    (originalCobleStrictTransformPuncture_range_eq K)

theorem originalCobleNormalizationRightLeg_range :
    (originalCobleNormalizationRightLeg K).opensRange =
      (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ originalCobleCurvePuncturedOpen K := by
  let n := literalOriginalAbsoluteNormalizationToQ K
  let V := originalCobleCurvePuncturedOpen K
  let a := morphismRestrict n V
  let _ : IsIso a := originalCobleNormalization_puncture_isIso K
  change (inv a ≫ (n ⁻¹ᵁ V).ι).opensRange = n ⁻¹ᵁ V
  exact (Scheme.Hom.opensRange_comp_of_isIso (inv a) (n ⁻¹ᵁ V).ι).trans
    (n ⁻¹ᵁ V).opensRange_ι

omit [CharZero K] [IsAlgClosed K] in
private theorem originalAIncl_range :
    (originalY0SpecInclusion K).opensRange = literalSexticQuotientY0Open K := by
  let U := literalSexticQuotientY0Open K
  change ((literalSexticQuotientY0ChartIso K).inv ≫ U.ι).opensRange = U
  exact (Scheme.Hom.opensRange_comp_of_isIso _ U.ι).trans U.opensRange_ι

omit [IsAlgClosed K] in
theorem originalCobleNormalizationLeftLeg_range :
    (literalOriginalNormalizationAChart K).opensRange =
      (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ literalSexticQuotientY0Open K := by
  have hPB := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (literalOriginalNormalizationAChart_isPullback K) (⊤ : (Spec (CommRingCat.of (AffineImageRing K))).Opens)
  simpa only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange,
    originalAIncl_range K] using hPB

theorem originalCobleStrictTransformLeftLeg_isOpenImmersion
    (g : Spec (CommRingCat.of (SrcA K)) ⟶ OriginalCobleActualStrictTransform K)
    (Hg : IsPullback (Spec.map (CommRingCat.ofHom (actualImageFactorRing K))) g
      (originalY0SpecInclusion K) (originalCobleActualStrictTransformToCurve K)) :
    IsOpenImmersion g :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) Hg
    (inferInstanceAs (IsOpenImmersion (originalY0SpecInclusion K)))

theorem originalCobleStrictTransformLeftLeg_range
    (g : Spec (CommRingCat.of (SrcA K)) ⟶ OriginalCobleActualStrictTransform K)
    (Hg : IsPullback (Spec.map (CommRingCat.ofHom (actualImageFactorRing K))) g
      (originalY0SpecInclusion K) (originalCobleActualStrictTransformToCurve K)) :
    let _ : IsOpenImmersion g := originalCobleStrictTransformLeftLeg_isOpenImmersion K g Hg
    g.opensRange =
      (originalCobleActualStrictTransformToCurve K) ⁻¹ᵁ literalSexticQuotientY0Open K := by
  let _ : IsOpenImmersion g := originalCobleStrictTransformLeftLeg_isOpenImmersion K g Hg
  have hPB := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    Hg (⊤ : (Spec (CommRingCat.of (AffineImageRing K))).Opens)
  simpa only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange,
    originalAIncl_range K] using hPB

end EPIPaperISexticProj.E0AlgebraicSpecialization
