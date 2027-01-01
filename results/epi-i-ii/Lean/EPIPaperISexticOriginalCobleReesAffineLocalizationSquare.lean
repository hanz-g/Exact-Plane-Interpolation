import EPIPaperISexticOriginalCobleReesAffinePuncture
import EPIPaperISexticOriginalCobleStrictTransformCore

/-! Real chart-side localization square for the original old Rees arm:
the localization arrow is the left edge, and the actual puncture
inclusion is the right edge, of the same Cartesian square. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalCobleOldReesChartRing (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :=
  actualReesChart (OriginalCobleOldCoordinateCenter K) t

abbrev originalCobleOldReesChartCoeff (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    OriginalCobleOldReesChartRing K t :=
  algebraMap (Poly₂ K) (OriginalCobleOldReesChartRing K t) t.val

abbrev OriginalCobleOldReesChartLocalized (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :=
  Localization.Away (originalCobleOldReesChartCoeff K t)

abbrev originalCobleOldReesLocalizationMap (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    OriginalCobleOldReesChartRing K t →+* OriginalCobleOldReesChartLocalized K t :=
  algebraMap _ _

abbrev originalCobleOldReesLocalizationArrow (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    Spec (CommRingCat.of (OriginalCobleOldReesChartLocalized K t)) ⟶
      Spec (CommRingCat.of (OriginalCobleOldReesChartRing K t)) :=
  Spec.map (CommRingCat.ofHom (originalCobleOldReesLocalizationMap K t))

theorem originalCobleOldReesLocalizationArrow_isOpenImmersion
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    IsOpenImmersion (originalCobleOldReesLocalizationArrow K t) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (OriginalCobleOldReesChartRing K t))
    (originalCobleOldReesChartCoeff K t)

theorem originalCobleOldReesAffineToGlued_isOpenImmersion
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    IsOpenImmersion (originalCobleOldReesAffineToGlued K t) := by
  let _ : IsOpenImmersion (originalCobleOldLeftEmbedding K) :=
    originalCobleOldLeftEmbedding_isOpenImmersion K
  let _ : IsOpenImmersion (originalCobleOldReesAffineToLeft K t) := by
    change IsOpenImmersion (Proj.awayι (ReesG (OriginalCobleOldCoordinateCenter K))
      (actualReesMonomial (OriginalCobleOldCoordinateCenter K) t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1))
    infer_instance
  change IsOpenImmersion (originalCobleOldReesAffineToLeft K t ≫ originalCobleOldLeftEmbedding K)
  infer_instance

attribute [local instance] originalCobleOldReesLocalizationArrow_isOpenImmersion
  originalCobleOldReesAffineToGlued_isOpenImmersion

private theorem oldReesLocalizationRange (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    (originalCobleOldReesLocalizationArrow K t).opensRange =
      PrimeSpectrum.basicOpen (originalCobleOldReesChartCoeff K t) :=
  Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (OriginalCobleOldReesChartRing K t))
    (originalCobleOldReesChartCoeff K t)

private theorem oldReesLocalized_range_le (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    Set.range (originalCobleOldReesLocalizationArrow K t ≫ originalCobleOldReesAffineToGlued K t) ⊆
      Set.range (originalCobleOldPuncturedLeg K) := by
  let ℓ := originalCobleOldReesLocalizationArrow K t
  let a := originalCobleOldReesAffineToGlued K t
  let P := originalCobleOldPuncturedOpen K
  rintro _ ⟨x, rfl⟩
  have hx : ℓ x ∈ ℓ.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩
  have hh : ℓ.opensRange = a ⁻¹ᵁ P :=
    (oldReesLocalizationRange K t).trans (originalCobleOldReesAffine_preimage_puncture K t).symm
  have hy : ℓ x ∈ a ⁻¹ᵁ P :=
    Eq.mp (congrArg (fun W : (Spec (CommRingCat.of (OriginalCobleOldReesChartRing K t))).Opens =>
      ℓ x ∈ W) hh) hx
  change (ℓ ≫ a) x ∈ Set.range P.ι
  rw [P.range_ι, Scheme.Hom.comp_apply]
  exact (Scheme.Hom.mem_preimage a).mp hy

def originalCobleOldReesLocalizedToPuncture (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    Spec (CommRingCat.of (OriginalCobleOldReesChartLocalized K t)) ⟶
      (originalCobleOldPuncturedOpen K).toScheme :=
  IsOpenImmersion.lift (originalCobleOldPuncturedLeg K)
    (originalCobleOldReesLocalizationArrow K t ≫ originalCobleOldReesAffineToGlued K t)
    (oldReesLocalized_range_le K t)

theorem originalCobleOldReesLocalizedToPuncture_fac
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    originalCobleOldReesLocalizedToPuncture K t ≫ originalCobleOldPuncturedLeg K =
      originalCobleOldReesLocalizationArrow K t ≫ originalCobleOldReesAffineToGlued K t :=
  IsOpenImmersion.lift_fac _ _ (oldReesLocalized_range_le K t)

theorem originalCobleOldReesLocalizedToPuncture_isOpenImmersion
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    IsOpenImmersion (originalCobleOldReesLocalizedToPuncture K t) := by
  let j := originalCobleOldPuncturedLeg K
  let z := originalCobleOldReesLocalizedToPuncture K t
  let _ : IsOpenImmersion j := (inferInstance : IsOpenImmersion (originalCobleOldPuncturedOpen K).ι)
  let _ : IsOpenImmersion (z ≫ j) :=
    (congrArg (fun f => IsOpenImmersion f) (originalCobleOldReesLocalizedToPuncture_fac K t)).mpr
      (inferInstance : IsOpenImmersion
        (originalCobleOldReesLocalizationArrow K t ≫ originalCobleOldReesAffineToGlued K t))
  exact IsOpenImmersion.of_comp z j

attribute [local instance] originalCobleOldReesLocalizedToPuncture_isOpenImmersion

theorem originalCobleOldReesLocalized_isPullback
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    IsPullback (originalCobleOldReesLocalizedToPuncture K t)
      (originalCobleOldReesLocalizationArrow K t) (originalCobleOldPuncturedLeg K)
      (originalCobleOldReesAffineToGlued K t) := by
  let j := originalCobleOldPuncturedLeg K
  let a := originalCobleOldReesAffineToGlued K t
  let _ : IsOpenImmersion j := (inferInstance : IsOpenImmersion (originalCobleOldPuncturedOpen K).ι)
  have hj : j.opensRange = originalCobleOldPuncturedOpen K :=
    (originalCobleOldPuncturedOpen K).opensRange_ι
  apply IsOpenImmersion.isPullback
  · exact (originalCobleOldReesLocalizedToPuncture_fac K t).symm
  · exact (congrArg (fun U : (OriginalCobleGluedOldArm K).Opens => a ⁻¹ᵁ U) hj).trans
      ((originalCobleOldReesAffine_preimage_puncture K t).trans (oldReesLocalizationRange K t).symm)

abbrev originalCobleOldReesAffineImage (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    (OriginalCobleGluedOldArm K).Opens :=
  originalCobleOldReesAffineToGlued K t ''ᵁ ⊤

theorem originalCobleOldReesLocalized_image
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    originalCobleOldReesLocalizedToPuncture K t ''ᵁ ⊤ =
      originalCobleOldPuncturedLeg K ⁻¹ᵁ originalCobleOldReesAffineImage K t := by
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (originalCobleOldReesLocalized_isPullback K t).flip
    (⊤ : (Spec (CommRingCat.of (OriginalCobleOldReesChartRing K t))).Opens)
  simpa only [Scheme.Hom.preimage_top] using h

end EPIPaperISexticProj.E0AlgebraicSpecialization
