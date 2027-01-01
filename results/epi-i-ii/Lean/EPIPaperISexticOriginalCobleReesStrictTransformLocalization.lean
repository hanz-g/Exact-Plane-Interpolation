import EPIPaperISexticOriginalCobleReesAffineLocalizationSections
import EPIPaperISexticOriginalCobleStrictTransformChartContraction

/-! The actual Γ-ideal on an original left Rees chart is the contraction
of the actual punctured sextic ideal through the literal localization
of that chart ring, via the two original Γ isomorphisms. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleOldReesAffineToGlued_isOpenImmersion
  originalCobleOldReesLocalizedToPuncture_isOpenImmersion

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))

def originalCobleOldReesAffineOpen : (OriginalCobleGluedOldArm K).affineOpens :=
  ⟨originalCobleOldReesAffineImage K t,
    (isAffineOpen_top (Spec (CommRingCat.of (OriginalCobleOldReesChartRing K t)))).image_of_isOpenImmersion
      (originalCobleOldReesAffineToGlued K t)⟩

theorem originalCobleOldReesAffinePuncture_isAffine :
    IsAffineOpen ((originalCobleOldPuncturedLeg K) ⁻¹ᵁ (originalCobleOldReesAffineOpen K t).val) := by
  change IsAffineOpen (originalCobleOldPuncturedLeg K ⁻¹ᵁ originalCobleOldReesAffineImage K t)
  rw [← originalCobleOldReesLocalized_image K t]
  exact (isAffineOpen_top (Spec (CommRingCat.of (OriginalCobleOldReesChartLocalized K t)))).image_of_isOpenImmersion
    (originalCobleOldReesLocalizedToPuncture K t)

abbrev originalCobleOldReesPunctureSexticIdeal :
    Ideal Γ((originalCobleOldPuncturedOpen K).toScheme,
      originalCobleOldPuncturedLeg K ⁻¹ᵁ originalCobleOldReesAffineImage K t) :=
  (((literalSexticOriginalQuotientToPlane K).ker.comap (originalCobleGluedOldProjection K)).comap
    (originalCobleOldPuncturedLeg K)).ideal
      ⟨originalCobleOldPuncturedLeg K ⁻¹ᵁ originalCobleOldReesAffineImage K t,
        originalCobleOldReesAffinePuncture_isAffine K t⟩

theorem originalCobleOldReesStrictTransformIdeal_localization_contract :
    ((originalCobleStrictTransformIdeal K).ideal (originalCobleOldReesAffineOpen K t)).map
      (originalCobleOldReesBaseSections K t).hom =
    ((originalCobleOldReesPunctureSexticIdeal K t).map
      (originalCobleOldReesLocalizedSections K t).hom).comap
        (originalCobleOldReesLocalizationMap K t) := by
  let Y := OriginalCobleGluedOldArm K
  let j := originalCobleOldPuncturedLeg K
  let V := originalCobleOldReesAffineImage K t
  let W := originalCobleOldReesAffineOpen K t
  let J := originalCobleOldReesPunctureSexticIdeal K t
  let I := (originalCobleStrictTransformIdeal K).ideal W
  let f := (j.app V).hom
  let μ := originalCobleOldReesBaseSections K t
  let ν := originalCobleOldReesLocalizedSections K t
  let ρ := originalCobleOldReesLocalizationMap K t
  have hI : I = J.comap f := originalCobleStrictTransformIdeal_affine_comap_puncture K W
    (originalCobleOldReesAffinePuncture_isAffine K t)
  let _ : IsIso μ := originalCobleOldReesBaseSections_isIso K t
  let _ : IsIso ν := originalCobleOldReesLocalizedSections_isIso K t
  have hμ : Function.Bijective μ.hom := ConcreteCategory.bijective_of_isIso μ
  have hν : Function.Bijective ν.hom := ConcreteCategory.bijective_of_isIso ν
  have hsq := originalCobleOldReesSections_localization_square K t
  have hρ (x : Γ(Y, V)) : ρ (μ.hom x) = ν.hom (f x) :=
    (congrArg (fun q : Γ(Y,V) ⟶ CommRingCat.of (OriginalCobleOldReesChartLocalized K t) =>
      q.hom x) hsq).symm
  change I.map μ.hom = (J.map ν.hom).comap ρ
  ext b
  constructor
  · intro hb
    obtain ⟨x,hx,hxb⟩ := (Ideal.mem_map_iff_of_surjective μ.hom hμ.2).mp hb
    have hJ : f x ∈ J := by
      rw [hI] at hx
      exact hx
    change ρ b ∈ J.map ν.hom
    rw [← hxb, hρ]
    exact Ideal.mem_map_of_mem ν.hom hJ
  · intro hb
    obtain ⟨x,rfl⟩ := hμ.2 b
    change ρ (μ.hom x) ∈ J.map ν.hom at hb
    rw [hρ] at hb
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective ν.hom hν.2).mp hb
    have he : y = f x := hν.1 hyx
    have hx : x ∈ I := by
      rw [hI]
      change f x ∈ J
      exact he ▸ hy
    exact Ideal.mem_map_of_mem μ.hom hx

end EPIPaperISexticProj.E0AlgebraicSpecialization
