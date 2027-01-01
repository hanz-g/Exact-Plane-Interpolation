import EPIPaperISexticOriginalCobleStrictTransformRestriction

/-! The actual schematic closure in the original glued arm has a
canonical morphism to the original sextic. This is not a normality or
finiteness assertion about that strict-transform projection. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalCobleActualStrictTransform :=
  (originalCobleStrictTransformIdeal K).subscheme

abbrev originalCobleActualStrictTransformInclusion :
    OriginalCobleActualStrictTransform K ⟶ OriginalCobleGluedOldArm K :=
  (originalCobleStrictTransformIdeal K).subschemeι

abbrev originalCoblePuncturedSexticToCurve :
    OriginalCoblePuncturedSextic K ⟶ LiteralSexticQuotientProj K :=
  pullback.snd (originalCobleOldPuncturedLeg K ≫ originalCobleGluedOldProjection K)
    (literalSexticOriginalQuotientToPlane K)

private theorem originalCoblePuncturedSexticToCurve_over_plane :
    originalCoblePuncturedSexticToOld K ≫ originalCobleGluedOldProjection K =
      originalCoblePuncturedSexticToCurve K ≫ literalSexticOriginalQuotientToPlane K := by
  let i := originalCoblePuncturedSexticInclusion K
  let j := originalCobleOldPuncturedLeg K
  let π := originalCobleGluedOldProjection K
  exact (Category.assoc i j π).trans (pullback.condition (f := j ≫ π))

theorem originalCobleActualStrictTransform_plane_kernel_le :
    (literalSexticOriginalQuotientToPlane K).ker ≤
      (originalCobleActualStrictTransformInclusion K ≫ originalCobleGluedOldProjection K).ker := by
  let q := literalSexticOriginalQuotientToPlane K
  let d := originalCoblePuncturedSexticToCurve K
  let f := originalCoblePuncturedSexticToOld K
  let π := originalCobleGluedOldProjection K
  let j := originalCobleActualStrictTransformInclusion K
  have hJ : j.ker = f.ker := (originalCobleStrictTransformIdeal K).ker_subschemeι
  have h : (j ≫ π).ker = (d ≫ q).ker :=
    (Scheme.Hom.ker_comp j π).trans
      ((congrArg (fun I : (OriginalCobleGluedOldArm K).IdealSheafData => I.map π) hJ).trans
        ((Scheme.Hom.ker_comp f π).symm.trans
          (congrArg (fun a : OriginalCoblePuncturedSextic K ⟶ EPIPaperI.ActualPlaneChartZero.NativeScheme.originalPlane K => a.ker)
            (originalCoblePuncturedSexticToCurve_over_plane K))))
  exact (Scheme.Hom.le_ker_comp d q).trans_eq h.symm

def originalCobleActualStrictTransformToCurve :
    OriginalCobleActualStrictTransform K ⟶ LiteralSexticQuotientProj K := by
  let q := literalSexticOriginalQuotientToPlane K
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  exact IsClosedImmersion.lift q
    (originalCobleActualStrictTransformInclusion K ≫ originalCobleGluedOldProjection K)
    (originalCobleActualStrictTransform_plane_kernel_le K)

theorem originalCobleActualStrictTransformToCurve_over_plane :
    originalCobleActualStrictTransformToCurve K ≫ literalSexticOriginalQuotientToPlane K =
      originalCobleActualStrictTransformInclusion K ≫ originalCobleGluedOldProjection K := by
  let q := literalSexticOriginalQuotientToPlane K
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  exact IsClosedImmersion.lift_fac q _ (originalCobleActualStrictTransform_plane_kernel_le K)

theorem originalCobleActualStrictTransformToCurve_on_punctured :
    (originalCoblePuncturedSexticToOld K).toImage ≫ originalCobleActualStrictTransformToCurve K =
      originalCoblePuncturedSexticToCurve K := by
  let q := literalSexticOriginalQuotientToPlane K
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  let f := originalCoblePuncturedSexticToOld K
  let j := originalCobleActualStrictTransformInclusion K
  let π := originalCobleGluedOldProjection K
  let h := originalCobleActualStrictTransformToCurve K
  apply (cancel_mono q).mp
  exact (Category.assoc f.toImage h q).trans
    ((congrArg (fun g => f.toImage ≫ g) (originalCobleActualStrictTransformToCurve_over_plane K)).trans
      ((Category.assoc f.toImage j π).symm.trans
        ((congrArg (fun g => g ≫ π) f.toImage_imageι).trans
          (originalCoblePuncturedSexticToCurve_over_plane K))))

theorem originalCoblePuncturedSexticToActualStrictTransform_isDominant :
    IsDominant (originalCoblePuncturedSexticToOld K).toImage := by
  let f := originalCoblePuncturedSexticToOld K
  let _ : QuasiCompact f := originalCoblePuncturedSexticToOld_quasiCompact K
  exact (inferInstance : IsDominant f.toImage)

end EPIPaperISexticProj.E0AlgebraicSpecialization
