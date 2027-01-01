import BiranIIAffineReesPrincipalOffCenter
import BiranIIOriginalAbsoluteFirstCenterCover
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! The Rees chart is the identity over the inverse image of the complement of the centre. -/
namespace BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.AffineReesPrincipalOffCenter BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart BiranII.OriginalFirstCenterChartRees
open reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

private theorem iso_on_smaller_open
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (h : U ≤ V)
    (hV : IsIso (f ∣_ V)) : IsIso (f ∣_ U) := by
  let W : V.toScheme.Opens := V.ι ⁻¹ᵁ U
  have hImg : V.ι ''ᵁ W = U :=
    (V.ι.image_preimage_eq_opensRange_inf U).trans
      ((congrArg (fun O : Y.Opens => O ⊓ U) V.opensRange_ι).trans (inf_eq_right.mpr h))
  let _ : IsIso (f ∣_ V) := hV
  have hn : IsIso ((f ∣_ V) ∣_ W) := inferInstance
  have hi : IsIso (f ∣_ (V.ι ''ᵁ W)) :=
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict f V W)).mp hn
  exact Eq.mp (congrArg (fun O : Y.Opens => IsIso (f ∣_ O)) hImg) hi

/-- Off the zero locus of J, the same original coefficient morphism
of the affine Rees scheme restricts to an isomorphism. -/
theorem actual_affine_rees_restrict_isIso_of_disjoint_zero_locus
    {R : Type u} [CommRing R] (J : Ideal R) (U : (Spec (CommRingCat.of R)).Opens)
    (hU : Disjoint (U : Set ↥(Spec (CommRingCat.of R))) (PrimeSpectrum.zeroLocus (J : Set R))) :
    IsIso ((Proj.toSpecCoeff (R := R) (grade J)) ∣_ U) := by
  let f := Proj.toSpecCoeff (R := R) (grade J)
  let V (a : J) : U.toScheme.Opens :=
    U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (a : R)
  have hV : (⨆ a, V a) = ⊤ := by
    refine top_le_iff.mp fun z _ => TopologicalSpace.Opens.mem_iSup.mpr ?_
    have hz : ¬ (J : Set R) ⊆ (z.val : PrimeSpectrum R).asIdeal :=
      Set.disjoint_left.mp hU z.property
    obtain ⟨a, ha, haz⟩ := Set.not_subset.mp hz
    exact ⟨⟨a, ha⟩, haz⟩
  change IsIso (f ∣_ U)
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) V hV]
  intro a
  apply ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f U (V a))).mpr
  have hD : IsIso (f ∣_ PrimeSpectrum.basicOpen (a : R)) :=
    actual_affine_rees_restrict_basic_open_isIso J (a : R) a.property
  exact (MorphismProperty.isomorphisms.iff _).mpr
    (iso_on_smaller_open f (U.ι.image_preimage_le _) hD)

section Original
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ l, p l ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData) (i : ι)

theorem actual_original_first_chart_support_is_physical_zero_locus
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    ((I.comap (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv))).support : Set ↥(Spec (CommRingCat.of (Polynomial A)))) =
      PrimeSpectrum.zeroLocus ((originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)) : Set (Polynomial A)) := by
  let R := Polynomial A
  let S := Spec (CommRingCat.of R)
  let e := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
  let J : Ideal R := originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  have hK : I.comap j = Scheme.IdealSheafData.ofIdealTop (J.map e.hom) := by
    dsimp only [J, e, j]
    rw [actual_first_center_chart_ideal_readback (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (I := I) (i := i) (avoid := avoid) (hI := hI) (hp := hp)]
    exact actual_original_finite_center_on_own_chart_polynomial (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (I := I) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  have hmap : (J.map e.hom).comap e.hom = J :=
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso e)
  have hset : e ⁻¹' (J.map e.hom : Set Γ(S, ⊤)) = (J : Set R) :=
    congrArg (fun K : Ideal R => (K : Set R)) hmap
  change ((I.comap j).support : Set ↥S) = PrimeSpectrum.zeroLocus (J : Set R)
  rw [hK]
  change S.zeroLocus (U := ⊤) (J.map e.hom) = PrimeSpectrum.zeroLocus (J : Set R)
  exact (AlgebraicGeometry.Spec_zeroLocus (R := CommRingCat.of R) _).trans
    (congrArg PrimeSpectrum.zeroLocus hset)

theorem actual_original_first_chart_restrict_off_support_isIso
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    IsIso ((Proj.toSpecCoeff (R := Polynomial A) (grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)))) ∣_ ((originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) ⁻¹ᵁ (originalAbsoluteFirstCenterOffSupport (π := π) I))) := by
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let J := originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)
  have hs : ((I.comap j).support : Set ↥(Spec (CommRingCat.of (Polynomial A)))) =
      PrimeSpectrum.zeroLocus (J : Set (Polynomial A)) :=
    actual_original_first_chart_support_is_physical_zero_locus (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (I := I) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  apply actual_affine_rees_restrict_isIso_of_disjoint_zero_locus J
  refine Set.disjoint_left.mpr ?_
  intro z hz hJ
  change ¬ j z ∈ (I.support : Set ↥(pullback π (originalParameterProjection k))) at hz
  apply hz
  have hloc : z ∈ (I.comap j).support :=
    (congrArg (fun S : Set ↥(Spec (CommRingCat.of (Polynomial A))) => z ∈ S) hs).mpr hJ
  rw [Scheme.IdealSheafData.support_comap] at hloc
  exact hloc

theorem actual_original_first_chart_restrict_center_avoiding_overlap_isIso
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v)
    (O : (pullback π (originalParameterProjection k)).Opens)
    (hO : O ≤ originalAbsoluteFirstCenterOffSupport (π := π) I) :
    IsIso ((Proj.toSpecCoeff (R := Polynomial A)
      (grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)))) ∣_
      ((originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) ⁻¹ᵁ O)) := by
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  have hW := actual_original_first_chart_restrict_off_support_isIso (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (I := I) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  exact iso_on_smaller_open _ (j.preimage_mono hO) hW
end Original
end
end BiranII.OriginalAbsoluteFirstCenterOffSupportProj
