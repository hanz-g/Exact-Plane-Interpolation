import EPIPaperISexticOriginalCobleOldActualSeparatorLeftArrow
import EPIPaperISexticOriginalOldReesRatioPreimage

/-! With the same separator on both original left Rees cells, the
preimage of the second cut is the basic open of the literal ratio on
the first cut. The separator itself is already invertible there. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev L := OriginalCobleOldLeftReesArm K
private abbrev π := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
private abbrev a (t : OldReesOverlapIndex K) := originalCobleOldReesAffineToLeft K t
private abbrev j := originalCobleOldLeftEmbedding K
private abbrev C (t : OldReesOverlapIndex K) (s : Poly₂ K) := CommRingCat.of (Cut (I K) t s)
private abbrev n (t : OldReesOverlapIndex K) (s : Poly₂ K) :
    Spec (C K t s) ⟶ Spec (CommRingCat.of (OldReesOverlapChart K t)) :=
  Spec.map (CommRingCat.ofHom (includeChart (I K) t s))
private abbrev f (t : OldReesOverlapIndex K) (s : Poly₂ K) :=
  originalCobleOldActualSeparatorLeftArrow K t s

local instance oldSepUnderlying_isOpen (t : OldReesOverlapIndex K) :
    IsOpenImmersion (a K t) := by
  change IsOpenImmersion (Proj.awayι (reesAlgebra.grade (I K)) (actualReesMonomial (I K) t)
    (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.one_pos)
  rw [← Proj.basicOpenIsoSpec_inv_ι]
  infer_instance

local instance oldSepLocalization_isOpen (t : OldReesOverlapIndex K) (s : Poly₂ K) :
    IsOpenImmersion (n K t s) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (OldReesOverlapChart K t))
    (algebraMap (Poly₂ K) (OldReesOverlapChart K t) s)

local instance oldSepCut_isOpen (t : OldReesOverlapIndex K) (s : Poly₂ K) :
    IsOpenImmersion (f K t s) := originalCobleOldActualSeparatorLeftArrow_openImmersion K t s

theorem originalCobleOldActualSeparatorLeft_range (t : OldReesOverlapIndex K) (s : Poly₂ K) :
    (f K t s).opensRange = (a K t).opensRange ⊓ (π K) ⁻¹ᵁ PrimeSpectrum.basicOpen s := by
  let β := CommRingCat.ofHom (algebraMap (Poly₂ K) (OldReesOverlapChart K t))
  let V := (π K) ⁻¹ᵁ PrimeSpectrum.basicOpen s
  have hProj : a K t ≫ π K = Spec.map β := reesActualChart_awayι_projToBaseSpec (I K) t
  let W : (Spec (CommRingCat.of (Poly₂ K))).Opens := PrimeSpectrum.basicOpen s
  have hPre : (a K t) ⁻¹ᵁ V = PrimeSpectrum.basicOpen (β.hom s) := by
    have h₀ : (a K t) ⁻¹ᵁ V = (a K t ≫ π K) ⁻¹ᵁ W :=
      (Scheme.Hom.comp_preimage (a K t) (π K) W).symm
    have h₁ : (a K t ≫ π K) ⁻¹ᵁ W = (Spec.map β) ⁻¹ᵁ W :=
      congrArg (fun g => g ⁻¹ᵁ W) hProj
    have h₂ : (Spec.map β) ⁻¹ᵁ W = PrimeSpectrum.basicOpen (β.hom s) :=
      SpecMap_preimage_basicOpen β s
    exact h₀.trans (h₁.trans h₂)
  have hN : (n K t s).opensRange = (a K t) ⁻¹ᵁ V :=
    (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (OldReesOverlapChart K t))
      (β.hom s)).trans hPre.symm
  change (n K t s ≫ a K t).opensRange = (a K t).opensRange ⊓ V
  rw [Scheme.Hom.opensRange_comp, hN, Scheme.Hom.image_preimage_eq_opensRange_inf]

private theorem old_actual_left_chart_preimage (t t' : OldReesOverlapIndex K) :
    (a K t) ⁻¹ᵁ (a K t').opensRange = PrimeSpectrum.basicOpen (reesChartRatio (I K) t t') := by
  let _ : IsOpenImmersion (j K) := originalCobleOldLeftEmbedding_isOpenImmersion K
  have h := actual_old_Rees_overlap_preimage_ratio K t t'
  change (a K t ≫ j K) ⁻¹ᵁ (a K t' ≫ j K).opensRange = _ at h
  rwa [Scheme.Hom.comp_preimage, Scheme.Hom.opensRange_comp, Scheme.Hom.preimage_image_eq] at h

private theorem oldSep_basicOpen_unit {R : Type u} [CommRing R] {x : R} (h : IsUnit x) :
    PrimeSpectrum.basicOpen x = ⊤ := by
  apply top_unique
  intro p _
  change x ∉ p.asIdeal
  exact fun hx => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hx h)

theorem originalCobleOldActualSeparatorLeft_preimage_ratio (t t' : OldReesOverlapIndex K) (s : Poly₂ K) :
    (f K t s) ⁻¹ᵁ (f K t' s).opensRange =
      PrimeSpectrum.basicOpen (includeChart (I K) t s (reesChartRatio (I K) t t')) := by
  let W : (Spec (CommRingCat.of (Poly₂ K))).Opens := PrimeSpectrum.basicOpen s
  let V := (π K) ⁻¹ᵁ W
  let g := CommRingCat.ofHom (includeChart (I K) t s)
  let κ := CommRingCat.ofHom (coefficient (I K) t s)
  have hV : (f K t s) ⁻¹ᵁ V = ⊤ := by
    have h₀ : (f K t s) ⁻¹ᵁ V = (f K t s ≫ π K) ⁻¹ᵁ W :=
      (Scheme.Hom.comp_preimage (f K t s) (π K) W).symm
    have h₁ : (f K t s ≫ π K) ⁻¹ᵁ W = (Spec.map κ) ⁻¹ᵁ W :=
      congrArg (fun j => j ⁻¹ᵁ W) (originalCobleOldActualSeparatorLeftArrow_over_affine K t s)
    have h₂ : (Spec.map κ) ⁻¹ᵁ W = PrimeSpectrum.basicOpen (κ.hom s) :=
      SpecMap_preimage_basicOpen κ s
    have h₃ : PrimeSpectrum.basicOpen (κ.hom s) = ⊤ :=
      oldSep_basicOpen_unit (coefficient_unit (I K) t s)
    exact h₀.trans (h₁.trans (h₂.trans h₃))
  rw [originalCobleOldActualSeparatorLeft_range, Scheme.Hom.preimage_inf, hV, inf_top_eq]
  change (Spec.map g ≫ a K t) ⁻¹ᵁ (a K t').opensRange = _
  let x := reesChartRatio (I K) t t'
  have h₀ : (Spec.map g ≫ a K t) ⁻¹ᵁ (a K t').opensRange =
      (Spec.map g) ⁻¹ᵁ ((a K t) ⁻¹ᵁ (a K t').opensRange) :=
    Scheme.Hom.comp_preimage _ _ _
  have h₁ : (Spec.map g) ⁻¹ᵁ ((a K t) ⁻¹ᵁ (a K t').opensRange) =
      (Spec.map g) ⁻¹ᵁ PrimeSpectrum.basicOpen x :=
    congrArg (fun U : (Spec (CommRingCat.of (OldReesOverlapChart K t))).Opens =>
      (Spec.map g) ⁻¹ᵁ U) (old_actual_left_chart_preimage K t t')
  have h₂ : (Spec.map g) ⁻¹ᵁ PrimeSpectrum.basicOpen x = PrimeSpectrum.basicOpen (g.hom x) :=
    SpecMap_preimage_basicOpen g x
  exact h₀.trans (h₁.trans h₂)

end EPIPaperISexticProj.E0AlgebraicSpecialization
