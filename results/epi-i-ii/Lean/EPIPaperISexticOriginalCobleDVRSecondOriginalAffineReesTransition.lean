import EPIPaperISexticOriginalCobleDVRSecondOriginalAffineReesGraph
import EPIPaperICobleSecondNativeReesSectionTransition

/-! On any inclusion of affine opens of the actual first family, the
canonical graded coefficient map gives the geometric Cartesian
transition of the same original second-centre Rees models. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev first := originalCobleDVRFirstGlued K v
private abbrev centre := originalCobleDVRSecondCenter K v

theorem originalCobleDVRSecondCentre_restriction_eq {U V : (first K v).affineOpens} (h : V ≤ U) :
    ((centre K v).ideal U).map (originalCobleDVRSecondAffineRestriction K v h).hom =
      (centre K v).ideal V :=
  (centre K v).map_ideal h

abbrev originalCobleDVRSecondNativeAffineReesGradedMap
    {U V : (first K v).affineOpens} (h : V ≤ U) :
    reesAlgebra.grade ((centre K v).ideal U) →+*ᵍ reesAlgebra.grade ((centre K v).ideal V) :=
  nativeReesSectionGradedMap (originalCobleDVRSecondAffineRestriction K v h).hom
    (originalCobleDVRSecondCentre_restriction_eq K v h).le

theorem originalCobleDVRSecondNativeAffineReesGradedMap_relevant
    {U V : (first K v).affineOpens} (h : V ≤ U) :
    HomogeneousIdeal.irrelevant (reesAlgebra.grade ((centre K v).ideal V)) ≤
      (HomogeneousIdeal.irrelevant (reesAlgebra.grade ((centre K v).ideal U))).map
        (originalCobleDVRSecondNativeAffineReesGradedMap K v h) :=
  native_section_restriction_relevant (originalCobleDVRSecondAffineRestriction K v h).hom
    (originalCobleDVRSecondCentre_restriction_eq K v h)

abbrev originalCobleDVRSecondNativeAffineReesTransition
    {U V : (first K v).affineOpens} (h : V ≤ U) :
    OriginalCobleDVRSecondNativeAffineRees K v V ⟶ OriginalCobleDVRSecondNativeAffineRees K v U :=
  Proj.map (originalCobleDVRSecondNativeAffineReesGradedMap K v h)
    (originalCobleDVRSecondNativeAffineReesGradedMap_relevant K v h)

/-- Both arrows over the genuine affine opens, and the actual open
inclusion, not merely a scheme isomorphism of the affine Rees pieces. -/
theorem originalCobleDVRSecondNativeAffineReesTransition_cartesian
    {U V : (first K v).affineOpens} (h : V ≤ U) :
    IsPullback (originalCobleDVRSecondNativeAffineReesTransition K v h)
      (originalCobleDVRSecondNativeAffineReesToOpen K v V)
      (originalCobleDVRSecondNativeAffineReesToOpen K v U)
      ((first K v).homOfLE h) := by
  have hs := native_section_restriction_cartesian (originalCobleDVRSecondAffineRestriction K v h).hom
    (originalCobleDVRSecondCentre_restriction_eq K v h)
    (originalCobleDVRSecondAffineRestriction_flat K v h)
  refine hs.of_iso (.refl _) (.refl _) V.property.isoSpec.symm U.property.isoSpec.symm
    ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact originalCobleDVRSecondAffineRestriction_over_open K v h

end EPIPaperISexticProj.E0AlgebraicSpecialization
