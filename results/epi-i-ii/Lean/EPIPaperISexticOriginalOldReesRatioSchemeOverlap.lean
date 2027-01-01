import EPIPaperISexticOriginalOldReesRatioPreimage

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private def localization_to_affine (A : CommRingCat.{u}) (d : A) :
    Spec (CommRingCat.of (Localization.Away d)) ⟶ Spec A :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away d)))

private instance (A : CommRingCat.{u}) (d : A) :
    IsOpenImmersion (localization_to_affine A d) := by
  unfold localization_to_affine
  infer_instance

private theorem localization_range_eq_fst
    (A : CommRingCat.{u}) (d : A) {X B : Scheme.{u}}
    (f : Spec A ⟶ X) (g : B ⟶ X) [IsOpenImmersion g]
    (h : f ⁻¹ᵁ g.opensRange = PrimeSpectrum.basicOpen d) :
    Set.range (localization_to_affine A d) = Set.range (pullback.fst f g) := by
  have hl : (localization_to_affine A d).opensRange = PrimeSpectrum.basicOpen d :=
    Scheme.Hom.opensRange_localizationAway d
  have hr : (pullback.fst f g).opensRange = PrimeSpectrum.basicOpen d :=
    (Scheme.Hom.opensRange_pullbackFst g f).trans h
  change (localization_to_affine A d).opensRange.carrier = (pullback.fst f g).opensRange.carrier
  exact congrArg (fun V : (Spec A).Opens => V.carrier) (hl.trans hr.symm)

private def localization_overlap_iso (A : CommRingCat.{u}) (d : A) {X B : Scheme.{u}}
    (f : Spec A ⟶ X) (g : B ⟶ X) [IsOpenImmersion g]
    (h : f ⁻¹ᵁ g.opensRange = PrimeSpectrum.basicOpen d) :
    Spec (CommRingCat.of (Localization.Away d)) ≅ pullback f g :=
  IsOpenImmersion.isoOfRangeEq (localization_to_affine A d) (pullback.fst f g)
    (localization_range_eq_fst A d f g h)

private theorem localization_overlap_iso_hom_fst
    (A : CommRingCat.{u}) (d : A) {X B : Scheme.{u}}
    (f : Spec A ⟶ X) (g : B ⟶ X) [IsOpenImmersion g]
    (h : f ⁻¹ᵁ g.opensRange = PrimeSpectrum.basicOpen d) :
    (localization_overlap_iso A d f g h).hom ≫ pullback.fst f g = localization_to_affine A d :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (localization_range_eq_fst A d f g h)

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

attribute [local instance] actual_old_Rees_glued_chart_isOpenImmersion

abbrev oldReesRatioLocalization (s t : OldReesOverlapIndex K) : CommRingCat.{u} :=
  CommRingCat.of (Localization.Away (reesChartRatio (OriginalCobleOldCoordinateCenter K) s t))

abbrev oldReesRatioLeft (s t : OldReesOverlapIndex K) :
    Spec (oldReesRatioLocalization K s t) ⟶ Spec (CommRingCat.of (OldReesOverlapChart K s)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (OldReesOverlapChart K s) (oldReesRatioLocalization K s t)))

def actualOldReesRatioLocalizationOverlapIso (s t : OldReesOverlapIndex K) :
    Spec (oldReesRatioLocalization K s t) ≅
      pullback (originalCobleOldReesAffineToGlued K s) (originalCobleOldReesAffineToGlued K t) :=
  localization_overlap_iso (CommRingCat.of (OldReesOverlapChart K s))
    (reesChartRatio (OriginalCobleOldCoordinateCenter K) s t)
    (originalCobleOldReesAffineToGlued K s) (originalCobleOldReesAffineToGlued K t)
    (actual_old_Rees_overlap_preimage_ratio K s t)

theorem actual_old_Rees_ratio_iso_over_left (s t : OldReesOverlapIndex K) :
    (actualOldReesRatioLocalizationOverlapIso K s t).hom ≫
      pullback.fst (originalCobleOldReesAffineToGlued K s) (originalCobleOldReesAffineToGlued K t) =
        oldReesRatioLeft K s t :=
  localization_overlap_iso_hom_fst (CommRingCat.of (OldReesOverlapChart K s))
    (reesChartRatio (OriginalCobleOldCoordinateCenter K) s t)
    (originalCobleOldReesAffineToGlued K s) (originalCobleOldReesAffineToGlued K t)
    (actual_old_Rees_overlap_preimage_ratio K s t)

def actualOldReesRatioRight (s t : OldReesOverlapIndex K) :
    Spec (oldReesRatioLocalization K s t) ⟶ Spec (CommRingCat.of (OldReesOverlapChart K t)) :=
  (actualOldReesRatioLocalizationOverlapIso K s t).hom ≫
    pullback.snd (originalCobleOldReesAffineToGlued K s) (originalCobleOldReesAffineToGlued K t)

theorem actual_old_Rees_ratio_native_pullback_square (s t : OldReesOverlapIndex K) :
    IsPullback (oldReesRatioLeft K s t) (actualOldReesRatioRight K s t)
      (originalCobleOldReesAffineToGlued K s) (originalCobleOldReesAffineToGlued K t) := by
  let f := originalCobleOldReesAffineToGlued K s
  let g := originalCobleOldReesAffineToGlued K t
  let e := actualOldReesRatioLocalizationOverlapIso K s t
  let l := oldReesRatioLeft K s t
  have hl : e.hom ≫ pullback.fst f g = l := actual_old_Rees_ratio_iso_over_left K s t
  have hh : l ≫ f = (e.hom ≫ pullback.snd f g) ≫ g := by
    rw [← hl, Category.assoc, pullback.condition, Category.assoc]
  exact IsPullback.of_iso_pullback ⟨hh⟩ e hl rfl

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
