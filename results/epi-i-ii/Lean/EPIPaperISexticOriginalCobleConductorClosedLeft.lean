import EPIPaperISexticOriginalCobleConductorReesChart
import EPIPaperISexticOriginalCobleActualProperProjection
import EPIPaperISexticActualAffineImageFinite
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The closed lift of the actual normalization chart inside the whole
original left Rees arm, not just into one indexed open. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenRees TwoOpenRelativeGlue
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem originalCobleActualLeftProjection_isSeparated :
    IsSeparated (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) := by
  let p := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
  let π := originalCobleGluedOldProjection K
  let j := parameterization K
  let _ : IsProper π := originalCobleGluedOldProjection_isProper K
  let H := originalTwoOpen_left_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K)
    (originalCobleOldCenterIdeal K) rfl
  let e : OriginalCobleOldLeftReesArm K ≅ pullback π j := H.flip.isoPullback
  have he : e.hom ≫ pullback.snd π j = p := H.flip.isoPullback_hom_snd
  let _ : IsSeparated (pullback.snd π j) :=
    (inferInstance : IsProper (pullback.snd π j)).toIsSeparated
  have h : IsSeparated (e.hom ≫ pullback.snd π j) := inferInstance
  exact (congrArg (fun f => IsSeparated f) he).mp h

variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))
variable (hn : originalCobleAffineNormalizationFromPlane K t.val ≠ 0)
variable (hp : (OriginalCobleOldCoordinateCenter K).map (originalCobleAffineNormalizationFromPlane K) =
  Ideal.span {originalCobleAffineNormalizationFromPlane K t.val})

abbrev originalCobleConductorNormalizationToLeft :
    Spec (CommRingCat.of (SrcA K)) ⟶ OriginalCobleOldLeftReesArm K :=
  Spec.map (CommRingCat.ofHom (originalCobleConductorReesChartRingHom K t hn hp)) ≫
    originalCobleOldReesAffineToLeft K t

theorem originalCobleConductorNormalizationToLeft_isClosedImmersion :
    IsClosedImmersion (originalCobleConductorNormalizationToLeft K t hn hp) := by
  let J := OriginalCobleOldCoordinateCenter K
  let v := CommRingCat.ofHom (originalCobleConductorReesChartRingHom K t hn hp)
  let w := originalCobleOldReesAffineToLeft K t
  let l := originalCobleConductorNormalizationToLeft K t hn hp
  let p := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
  let ρ := CommRingCat.ofHom (originalCobleAffinePlaneQuotient K)
  let f := CommRingCat.ofHom (actualImageFactorRing K)
  let _ : IsClosedImmersion (Spec.map v) := IsClosedImmersion.spec_of_surjective v
    (originalCobleConductorReesChartRingHom_surjective K t hn hp)
  let _ : IsOpenImmersion w := inferInstanceAs
    (IsOpenImmersion (Proj.awayι (ReesG J) (actualReesMonomial J t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1)))
  let _ : IsSeparated p := originalCobleActualLeftProjection_isSeparated K
  let _ : IsClosedImmersion (Spec.map ρ) :=
    IsClosedImmersion.spec_of_surjective ρ Ideal.Quotient.mk_surjective
  let _ : IsFinite (Spec.map f) := (IsFinite.SpecMap_iff f).mpr (actualImageFactorRing_finite K)
  have hφ : ρ ≫ f = CommRingCat.ofHom (originalCobleAffineNormalizationFromPlane K) := by
    apply CommRingCat.hom_ext
    rfl
  have hF : l ≫ p = Spec.map f ≫ Spec.map ρ :=
    (originalCobleConductorReesChart_over_affine K t hn hp).trans
      ((congrArg Spec.map hφ.symm).trans (Spec.map_comp ρ f))
  let _ : IsFinite (l ≫ p) := (congrArg (fun g => IsFinite g) hF).mpr
    (inferInstance : IsFinite (Spec.map f ≫ Spec.map ρ))
  have hm : Mono l := (inferInstance : Mono (Spec.map v ≫ w))
  exact (IsClosedImmersion.iff_isFinite_and_mono l).mpr ⟨IsFinite.of_comp l p,hm⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
