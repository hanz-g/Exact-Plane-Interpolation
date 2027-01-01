import EPIPaperISexticOriginalCobleOldArmComplement

/-! Point-level puncture of the actual original left Rees arm.
The geometry uses the original two-open Cartesian square, not density
or a pulled twist. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalCobleOldLeftReesArm :=
  actualX₀Rees (originalCobleOldRosterA K) (originalCobleOldRosterB K)

abbrev originalCobleOldLeftOverlap : (OriginalCobleOldLeftReesArm K).Opens :=
  sourceOverlap (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)

abbrev originalCobleOldLeftEmbedding : OriginalCobleOldLeftReesArm K ⟶ OriginalCobleGluedOldArm K :=
  originalTwoOpenLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K)
    (originalCobleOldCenterIdeal K) rfl

abbrev originalCobleOldLeftImage : (OriginalCobleGluedOldArm K).Opens :=
  (originalCobleGluedOldProjection K) ⁻¹ᵁ originalOpen K

abbrev originalCobleOldDensePuncture : (OriginalCobleGluedOldArm K).Opens :=
  (originalCobleGluedOldProjection K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K

private theorem oldLeft_cartesian :
    IsPullback (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K))
      (originalCobleOldLeftEmbedding K) (parameterization K) (originalCobleGluedOldProjection K) :=
  originalTwoOpen_left_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K)
    (originalCobleOldCenterIdeal K) rfl

theorem originalCobleOldLeftEmbedding_isOpenImmersion : IsOpenImmersion (originalCobleOldLeftEmbedding K) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (oldLeft_cartesian K) (originalX₀CoverParameterization_openImmersion (K := K))

attribute [local instance] originalCobleOldLeftEmbedding_isOpenImmersion

theorem originalCobleOldLeftEmbedding_range :
    (originalCobleOldLeftEmbedding K).opensRange = originalCobleOldLeftImage K := by
  let _ : IsOpenImmersion (parameterization K) :=
    originalX₀CoverParameterization_openImmersion (K := K)
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (oldLeft_cartesian K) (⊤ : (affinePlane K).Opens)
  simpa only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange,
    originalX₀CoverParameterization_range (K := K)] using h

theorem originalCobleOldLeftEmbedding_puncture_preimage :
    (originalCobleOldLeftEmbedding K) ⁻¹ᵁ originalCobleOldDensePuncture K = originalCobleOldLeftOverlap K := by
  let j := originalCobleOldLeftEmbedding K
  let π := originalCobleGluedOldProjection K
  let p := parameterization K
  let q := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
  let U := originalCobleMarkedPlaneComplement K
  have hComp : q ≫ p = j ≫ π := (oldLeft_cartesian K).w
  calc
    j ⁻¹ᵁ (π ⁻¹ᵁ U) = (j ≫ π) ⁻¹ᵁ U := (Scheme.Hom.comp_preimage j π U).symm
    _ = (q ≫ p) ⁻¹ᵁ U := congrArg (fun f : OriginalCobleOldLeftReesArm K ⟶ originalPlane K =>
      f ⁻¹ᵁ U) hComp.symm
    _ = q ⁻¹ᵁ (p ⁻¹ᵁ U) := Scheme.Hom.comp_preimage q p U
    _ = originalCobleOldLeftOverlap K := congrArg (fun V : (originalPlane K).Opens =>
      q ⁻¹ᵁ (p ⁻¹ᵁ V)) (originalCobleOldCenter_complement_eq K).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
