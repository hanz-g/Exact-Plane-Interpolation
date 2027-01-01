import EPIPaperICriticalActualRelativeReesChart
import BiranIIAffineReesPrincipalOffCenter

/-! Restrict the same Paper I relative Rees projection to the complement
of its full affine center. Use only the ring-generic, already verified
principal Rees lemma (no Paper II family, parameters, or marking). -/
namespace EPIPaperI.CriticalActualRelativeReesOffCenterArm
open AlgebraicGeometry CategoryTheory TopologicalSpace
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open scoped AlgebraicGeometry BigOperators

noncomputable section
universe u
variable {k : Type u} [Field k]

def relativeCenterComplement (p : Marks k) : (Spec (CommRingCat.of (Plane k))).Opens :=
  ⨆ r : center p, PrimeSpectrum.basicOpen r.val

def relativeCenterComplementPiece (p : Marks k) (r : center p) :
    (relativeCenterComplement p).toScheme.Opens :=
  (relativeCenterComplement p).ι ⁻¹ᵁ PrimeSpectrum.basicOpen r.val

theorem relative_center_complement_membership (p : Marks k)
    (x : PrimeSpectrum (Plane k)) :
    x ∈ relativeCenterComplement p ↔ ¬ center p ≤ x.asIdeal := by
  change x ∈ (⨆ r : center p, PrimeSpectrum.basicOpen r.val) ↔ _
  rw [Opens.mem_iSup]
  constructor
  · rintro ⟨r, hr⟩ h
    exact hr (h r.property)
  · intro h
    have hsub : ¬ (center p : Set (Plane k)) ⊆ (x.asIdeal : Set (Plane k)) := h
    obtain ⟨r, hr, hnr⟩ := Set.not_subset.mp hsub
    exact ⟨⟨r, hr⟩, hnr⟩

private theorem relativeCenterComplementPiece_image (p : Marks k) (r : center p) :
    (relativeCenterComplement p).ι ''ᵁ relativeCenterComplementPiece p r =
      PrimeSpectrum.basicOpen r.val := by
  let V := relativeCenterComplement p
  let D : (Spec (CommRingCat.of (Plane k))).Opens := PrimeSpectrum.basicOpen r.val
  have hD : D ≤ V := le_iSup (fun b : center p => PrimeSpectrum.basicOpen b.val) r
  change V.ι ''ᵁ (V.ι ⁻¹ᵁ D) = D
  exact (V.ι.image_preimage_eq_opensRange_inf D).trans
    ((congrArg (fun T : (Spec (CommRingCat.of (Plane k))).Opens => T ⊓ D)
        V.opensRange_ι).trans (inf_eq_right.mpr hD))

private theorem relativeCenterComplementPiece_cover (p : Marks k) :
    (⨆ r, relativeCenterComplementPiece p r) = ⊤ := by
  let V := relativeCenterComplement p
  apply le_antisymm le_top
  intro y _
  have hy : V.ι y ∈ V.ι.opensRange := ⟨y, rfl⟩
  rw [V.opensRange_ι] at hy
  have hj : V.ι y ∈ ⨆ r : center p, PrimeSpectrum.basicOpen r.val := hy
  obtain ⟨r, hr⟩ := Opens.mem_iSup.mp hj
  exact Opens.mem_iSup.mpr ⟨r, hr⟩

private theorem relativeCenterComplementPiece_projection_isIso (p : Marks k) (r : center p) :
    IsIso (morphismRestrict (morphismRestrict (projection p) (relativeCenterComplement p))
      (relativeCenterComplementPiece p r)) := by
  let U : (Spec (CommRingCat.of (Plane k))).Opens := PrimeSpectrum.basicOpen r.val
  have hD : IsIso (morphismRestrict (projection p) U) :=
    BiranII.AffineReesPrincipalOffCenter.actual_affine_rees_restrict_basic_open_isIso
      (center p) r.val r.property
  let e : Arrow.mk (morphismRestrict (morphismRestrict (projection p) (relativeCenterComplement p))
        (relativeCenterComplementPiece p r)) ≅ Arrow.mk (morphismRestrict (projection p) U) :=
    morphismRestrictRestrict (projection p) _ _ ≪≫
      morphismRestrictEq (projection p) (relativeCenterComplementPiece_image p r)
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff e).mpr hD

theorem original_relative_rees_off_center_isIso (p : Marks k) :
    IsIso (morphismRestrict (projection p) (relativeCenterComplement p)) :=
  (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme)
    (f := morphismRestrict (projection p) (relativeCenterComplement p))
    (relativeCenterComplementPiece p) (relativeCenterComplementPiece_cover p)).mpr
      (relativeCenterComplementPiece_projection_isIso p)

/-- On each actual principal open of the off-center arm, every marked
ideal and every weighted product is the unit ideal. -/
theorem original_weighted_base_ideal_off_center_top
    (p : Marks k) (n : Fin 10 → ℕ) (r : center p) :
    (∏ i : Fin 10, mark p i ^ n i).map
        (algebraMap (Plane k) (Localization.Away r.val)) = ⊤ := by
  let f : Plane k →+* Localization.Away r.val := algebraMap _ _
  have hu : IsUnit (f r.val) := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away r.val) r.val
  have h (i : Fin 10) : (mark p i).map f = ⊤ :=
    Ideal.eq_top_of_isUnit_mem ((mark p i).map f)
      (Ideal.mem_map_of_mem f (Ideal.mem_iInf.mp r.property i)) hu
  change (Ideal.mapHom f) (∏ i : Fin 10, mark p i ^ n i) = _
  rw [map_prod]
  simp only [Ideal.mapHom_apply, Ideal.map_pow, h, ← Ideal.one_eq_top, one_pow, Finset.prod_const_one]

end
end EPIPaperI.CriticalActualRelativeReesOffCenterArm
