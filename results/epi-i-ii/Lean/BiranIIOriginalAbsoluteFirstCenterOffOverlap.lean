import BiranIIOriginalAbsoluteFirstCenterOffSupportProj

/-! The actual off-center overlap of one original affine chart with the
center complement, and its canonical arrow into that chart's actual Rees
scheme. This gives glue coordinates, not a global glued scheme. -/
namespace BiranII.OriginalAbsoluteFirstCenterOffOverlap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalFirstCenterAffineRange BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

/-- The true base open of the gluing seam for the fixed original chart. -/
def originalFirstChartOffOverlap :
    (pullback π (originalParameterProjection k)).Opens := (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val ⊓ (originalAbsoluteFirstCenterOffSupport (π := π) I)

/-- The actual inverse image of the center complement in the affine
parameter chart is the same base seam. -/
def originalFirstChartOffBaseIso :
    ((originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) ⁻¹ᵁ (originalAbsoluteFirstCenterOffSupport (π := π) I)).toScheme ≅ (originalFirstChartOffOverlap (v := v) (π := π) (hv := hv) (I := I)).toScheme := by
  let X := pullback π (originalParameterProjection k)
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let _ : IsOpenImmersion j := actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  let W := originalAbsoluteFirstCenterOffSupport (π := π) I
  let V : (Spec (CommRingCat.of (Polynomial A))).Opens := j ⁻¹ᵁ W
  have hU : (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val = j.opensRange :=
    actual_first_center_affine_range_is_opensRange (v := v) (π := π) (hv := hv)
  have hImg : j ''ᵁ V = (originalFirstChartOffOverlap (v := v) (π := π) (hv := hv) (I := I)) :=
    (j.image_preimage_eq_opensRange_inf W).trans
      (congrArg (fun U : X.Opens => U ⊓ W) hU.symm)
  exact (j.isoImage V) ≪≫ X.isoOfEq hImg

private theorem first_chart_off_base_iso_inv_over :
    (originalFirstChartOffBaseIso (v := v) (π := π) (hv := hv) (I := I)).inv ≫ ((originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) ⁻¹ᵁ (originalAbsoluteFirstCenterOffSupport (π := π) I)).ι ≫ (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) = (originalFirstChartOffOverlap (v := v) (π := π) (hv := hv) (I := I)).ι := by
  dsimp only [originalFirstChartOffBaseIso, Iso.trans_inv]
  rw [Category.assoc, Scheme.Hom.isoImage_inv_ι, Scheme.isoOfEq_inv_ι]

variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ l, p l ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (i : ι)

def originalFirstChartOffLiftIso
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    (originalFirstChartOffOverlap (v := v) (π := π) (hv := hv) (I := I)).toScheme ≅ ((Proj.toSpecCoeff (R := Polynomial A) (grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)))) ⁻¹ᵁ ((originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) ⁻¹ᵁ (originalAbsoluteFirstCenterOffSupport (π := π) I))).toScheme := by
  let q := (Proj.toSpecCoeff (R := Polynomial A) (grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))))
  let V := ((originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) ⁻¹ᵁ (originalAbsoluteFirstCenterOffSupport (π := π) I))
  let _ : IsIso (q ∣_ V) := actual_original_first_chart_restrict_off_support_isIso (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  exact (originalFirstChartOffBaseIso (v := v) (π := π) (hv := hv) (I := I)).symm ≪≫ (asIso (q ∣_ V)).symm

/-- This one arrow is reused by every smaller overlap of this same chart. -/
def originalFirstChartOffLift
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    (originalFirstChartOffOverlap (v := v) (π := π) (hv := hv) (I := I)).toScheme ⟶ Proj (grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))) :=
  (originalFirstChartOffLiftIso (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)).hom ≫ ((Proj.toSpecCoeff (R := Polynomial A) (grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)))) ⁻¹ᵁ ((originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) ⁻¹ᵁ (originalAbsoluteFirstCenterOffSupport (π := π) I))).ι

theorem actual_original_first_chart_off_lift_cartesian
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    IsPullback (𝟙 (originalFirstChartOffOverlap (v := v) (π := π) (hv := hv) (I := I)).toScheme) (originalFirstChartOffLift (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)) ((originalFirstChartOffBaseIso (v := v) (π := π) (hv := hv) (I := I)).inv ≫ ((originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) ⁻¹ᵁ (originalAbsoluteFirstCenterOffSupport (π := π) I)).ι) (Proj.toSpecCoeff (R := Polynomial A) (grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)))) := by
  let O := (originalFirstChartOffOverlap (v := v) (π := π) (hv := hv) (I := I))
  let V := ((originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) ⁻¹ᵁ (originalAbsoluteFirstCenterOffSupport (π := π) I))
  let q := (Proj.toSpecCoeff (R := Polynomial A) (grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))))
  let σ := (originalFirstChartOffBaseIso (v := v) (π := π) (hv := hv) (I := I))
  let L := originalFirstChartOffLiftIso (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  let γ := originalFirstChartOffLift (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  let _ : IsIso (q ∣_ V) := actual_original_first_chart_restrict_off_support_isIso (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  have hq : L.hom ≫ (q ∣_ V) = σ.inv := by
    change (σ.inv ≫ (asIso (q ∣_ V)).inv) ≫ (q ∣_ V) = σ.inv
    have hinv : (asIso (q ∣_ V)).inv ≫ (q ∣_ V) = 𝟙 V.toScheme :=
      (asIso (q ∣_ V)).inv_hom_id
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f : V.toScheme ⟶ V.toScheme => σ.inv ≫ f) hinv).trans (Category.comp_id _))
  change IsPullback (𝟙 O.toScheme) γ (σ.inv ≫ V.ι) q
  refine (isPullback_morphismRestrict q V).of_iso' L σ.symm (Iso.refl _) (Iso.refl _)
    (hq.trans (Category.id_comp _).symm) ?_ ?_ ?_
  · exact (Category.comp_id _).symm
  · exact (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem actual_original_first_chart_off_lift_over_product
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    (originalFirstChartOffLift (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)) ≫ (Proj.toSpecCoeff (R := Polynomial A) (grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)))) ≫ (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) = (originalFirstChartOffOverlap (v := v) (π := π) (hv := hv) (I := I)).ι := by
  let O := (originalFirstChartOffOverlap (v := v) (π := π) (hv := hv) (I := I))
  let V := ((originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) ⁻¹ᵁ (originalAbsoluteFirstCenterOffSupport (π := π) I))
  let j := (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv))
  let q := (Proj.toSpecCoeff (R := Polynomial A) (grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))))
  let σ := (originalFirstChartOffBaseIso (v := v) (π := π) (hv := hv) (I := I))
  let γ := originalFirstChartOffLift (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  have h := actual_original_first_chart_off_lift_cartesian (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  have hq : γ ≫ q = σ.inv ≫ V.ι := h.w.symm.trans (Category.id_comp _)
  have hb : σ.inv ≫ V.ι ≫ j = O.ι :=
    first_chart_off_base_iso_inv_over (v := v) (π := π) (hv := hv) (I := I)
  change γ ≫ q ≫ j = O.ι
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f : O.toScheme ⟶ Spec (CommRingCat.of (Polynomial A)) => f ≫ j) hq).trans
      ((Category.assoc _ _ _).trans hb))

end
end BiranII.OriginalAbsoluteFirstCenterOffOverlap
