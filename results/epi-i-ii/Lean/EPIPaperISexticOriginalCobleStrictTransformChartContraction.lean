import EPIPaperISexticOriginalCobleStrictTransformRestriction

/-! On an affine chart of the actual old scheme with affine puncture,
the original schematic strict-transform ideal is the contraction
through the actual puncture restriction. No principal-ideal or
same-support replacement of this ideal is used. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleOldPuncturedLeg_quasiCompact :
    QuasiCompact (originalCobleOldPuncturedLeg K) := by
  let j := originalCobleOldPuncturedLeg K
  let π := originalCobleGluedOldProjection K
  let _ : TopologicalSpace.NoetherianSpace (originalPlane K) :=
    originalCobleOldPlane_noetherianSpace K
  let _ : IsOpenImmersion (j ≫ π) := originalCobleOldPuncturedLeg_comp_isOpenImmersion K
  let _ : TopologicalSpace.NoetherianSpace
      (↥((originalCobleOldPuncturedOpen K).toScheme)) :=
    (j ≫ π).isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  exact quasiCompact_of_noetherianSpace_source j

theorem originalCobleStrictTransformIdeal_affine_comap_puncture
    (V : (OriginalCobleGluedOldArm K).affineOpens)
    (hV : IsAffineOpen ((originalCobleOldPuncturedLeg K) ⁻¹ᵁ V.val)) :
    (originalCobleStrictTransformIdeal K).ideal V =
      ((((literalSexticOriginalQuotientToPlane K).ker.comap (originalCobleGluedOldProjection K)).comap
        (originalCobleOldPuncturedLeg K)).ideal
          ⟨(originalCobleOldPuncturedLeg K) ⁻¹ᵁ V.val, hV⟩).comap
        ((originalCobleOldPuncturedLeg K).app V.val).hom := by
  let Y := OriginalCobleGluedOldArm K
  let P := (originalCobleOldPuncturedOpen K).toScheme
  let j := originalCobleOldPuncturedLeg K
  let s := originalCoblePuncturedSexticInclusion K
  let _ : QuasiCompact j := originalCobleOldPuncturedLeg_quasiCompact K
  have hMap : originalCobleStrictTransformIdeal K = s.ker.map j :=
    Scheme.Hom.ker_comp s j
  have hs : s.ker =
      ((literalSexticOriginalQuotientToPlane K).ker.comap
        (originalCobleGluedOldProjection K)).comap j :=
    originalCoblePuncturedSexticInclusion_ker K
  exact (congrArg (fun I : Y.IdealSheafData => I.ideal V) hMap).trans
    ((Scheme.IdealSheafData.ideal_map s.ker j V hV).trans
      (congrArg (fun I : P.IdealSheafData =>
        (I.ideal ⟨j ⁻¹ᵁ V.val, hV⟩).comap (j.app V.val).hom) hs))

end EPIPaperISexticProj.E0AlgebraicSpecialization
