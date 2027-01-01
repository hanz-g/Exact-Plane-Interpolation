import TauCeti.RingTheory.ReesAlgebra.AffineBlowup
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! The actual affine Rees scheme is unchanged over the coefficient open
D(a), for a member a of the same physical center ideal. This uses only
the installed affine chart equivalence and ordinary open restriction. -/
namespace BiranII.AffineReesPrincipalOffCenter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Any intermediate subalgebra inside R[1/a] localizes to R[1/a] at
the image of a. In particular this applies to the physical chart ring. -/
theorem affineReesChartCoefficientsLocalize
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (a : R) [IsLocalization.Away a S] (B : Subalgebra R S) :
    IsLocalization.Away (algebraMap R B a) S where
  map_units := by
    rintro ⟨_, n, rfl⟩
    simpa only [map_pow, ← IsScalarTower.algebraMap_apply R B S] using
      (IsLocalization.Away.algebraMap_isUnit (S := S) a).pow n
  surj z := by
    obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj a z
    refine ⟨(algebraMap R B c, ⟨(algebraMap R B a) ^ n, n, rfl⟩), ?_⟩
    change z * algebraMap B S ((algebraMap R B a) ^ n) = algebraMap B S (algebraMap R B c)
    simpa only [map_pow, ← IsScalarTower.algebraMap_apply R B S] using hc
  exists_of_eq {x y} h := by
    change (x : S) = (y : S) at h
    refine ⟨1, ?_⟩
    change (1 : B) * x = 1 * y
    simpa only [one_mul] using (Subtype.val_injective h : x = y)

variable {R : Type u} [CommRing R] (J : Ideal R) (a : R)

theorem actual_rees_coeff_basic_open_le_degree_one (ha : a ∈ J) :
    (Proj.toSpecCoeff (R := R) (grade J)) ⁻¹ᵁ PrimeSpectrum.basicOpen a ≤
      Proj.basicOpen (grade J) (monomialDegreeOne ha) := by
  let D : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen a
  let z := Proj.toSpecZero (grade J)
  let σ : CommRingCat.of R ⟶ CommRingCat.of (grade J 0) :=
    CommRingCat.ofHom (algebraMap R (grade J 0))
  let D₀ : (Spec (CommRingCat.of (grade J 0))).Opens :=
    PrimeSpectrum.basicOpen (algebraMap R (grade J 0) a)
  have hσ : (Spec.map σ) ⁻¹ᵁ D = D₀ := SpecMap_preimage_basicOpen σ a
  have hz : z ⁻¹ᵁ D₀ = Proj.basicOpen (grade J) (algebraMap R (reesAlgebra J) a) := by
    simpa only [z, D₀, SetLike.GradeZero.coe_algebraMap] using
      (Proj.toSpecZero_preimage_basicOpen (grade J) (algebraMap R (grade J 0) a))
  have hpre : (Proj.toSpecCoeff (R := R) (grade J)) ⁻¹ᵁ D =
      Proj.basicOpen (grade J) (algebraMap R (reesAlgebra J) a) := by
    change (z ≫ Spec.map σ) ⁻¹ᵁ D = _
    exact (Scheme.Hom.comp_preimage z (Spec.map σ) D).trans
      ((congrArg (fun O : (Spec (CommRingCat.of (grade J 0))).Opens => z ⁻¹ᵁ O) hσ).trans hz)
  have hspan : Ideal.span (Set.range ((↑) : J → R)) = J := by simp
  have hcover : (⨆ b : J, Proj.basicOpen (grade J) (monomialDegreeOne b.property)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade J) _
      (irrelevant_eq_span_monomialDegreeOne (s := ((↑) : J → R)) hspan).le
  intro x hx
  change x ∈ (Proj.toSpecCoeff (R := R) (grade J)) ⁻¹ᵁ D at hx
  rw [hpre] at hx
  obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (hcover.ge (show x ∈ (⊤ : (Proj (grade J)).Opens) from by trivial))
  have hmul : x ∈ Proj.basicOpen (grade J)
      (algebraMap R (reesAlgebra J) a * monomialDegreeOne b.property) :=
    (Proj.basicOpen_mul _ _ _).ge ⟨hx, hb⟩
  have hmul' : x ∈ Proj.basicOpen (grade J)
      (algebraMap R (reesAlgebra J) (b : R) * monomialDegreeOne ha) := by
    rw [algebraMap_mul_monomialDegreeOne_eq ha b.property]
    exact hmul
  exact ((Proj.basicOpen_mul _ _ _).le hmul').2

private def physicalDegreeOneChart (ha : a ∈ J) :
    Spec (CommRingCat.of (J.affineBlowup a (Localization.Away a))) ⟶ Proj (grade J) :=
  Spec.map (awayEquivAffineBlowup (Localization.Away a) ha).toRingEquiv.toCommRingCatIso.hom ≫
    Proj.awayι (grade J) (monomialDegreeOne ha) (monomialDegreeOne_mem_grade ha) one_pos

private theorem physicalDegreeOneChart_over_base (ha : a ∈ J) :
    physicalDegreeOneChart J a ha ≫ Proj.toSpecCoeff (R := R) (grade J) =
    Spec.map (CommRingCat.ofHom (algebraMap R (J.affineBlowup a (Localization.Away a)))) := by
  rw [physicalDegreeOneChart, Category.assoc, Proj.awayι_toSpecCoeff,
    RingEquiv.toCommRingCatIso_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : R →+* J.affineBlowup a (Localization.Away a) =>
    Spec.map (CommRingCat.ofHom f))
  let E : HomogeneousLocalization.Away (grade J) (monomialDegreeOne ha) ≃ₐ[R]
      J.affineBlowup a (Localization.Away a) := awayEquivAffineBlowup (Localization.Away a) ha
  apply RingHom.ext
  intro r
  change E (algebraMap R (HomogeneousLocalization.Away (grade J) (monomialDegreeOne ha)) r) =
    algebraMap R (J.affineBlowup a (Localization.Away a)) r
  let H : Type u := HomogeneousLocalization.Away (grade J) (monomialDegreeOne ha)
  let Q : Type u := ↥(J.affineBlowup a (Localization.Away a))
  let F : H →+* Q := E.toRingEquiv.toRingHom
  have hOne : E (1 : H) = (1 : Q) := map_one F
  have hSmul : E (r • (1 : H)) = r • E (1 : H) :=
    @AlgEquiv.map_smul' R H Q _ _ _ _ _ _ E r (1 : H)
  simpa only [Algebra.algebraMap_eq_smul_one] using
    hSmul.trans (congrArg (fun q : Q => r • q) hOne)

/-- Over D(a) the map is the spectrum of the original coefficient
localization followed by the actual degree-one Rees chart arrow. -/
def affineReesPrincipalOffCenterMap (ha : a ∈ J) :
    Spec (CommRingCat.of (Localization.Away a)) ⟶ Proj (grade J) :=
  Spec.map (CommRingCat.ofHom (algebraMap (J.affineBlowup a (Localization.Away a))
    (Localization.Away a))) ≫ physicalDegreeOneChart J a ha

theorem actual_affine_rees_principal_off_center_cartesian (ha : a ∈ J) :
    IsPullback (𝟙 (Spec (CommRingCat.of (Localization.Away a))))
      (affineReesPrincipalOffCenterMap J a ha)
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))))
      (Proj.toSpecCoeff (R := R) (grade J)) := by
  let S := Localization.Away a
  let Q := J.affineBlowup a S
  let c := physicalDegreeOneChart J a ha
  let p := Proj.toSpecCoeff (R := R) (grade J)
  let b := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let g := Spec.map (CommRingCat.ofHom (algebraMap Q S))
  let e := affineReesPrincipalOffCenterMap J a ha
  let a' : Q := algebraMap R Q a
  let D : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen a
  let _ : IsLocalization.Away a' S := affineReesChartCoefficientsLocalize a Q
  let _ : IsOpenImmersion g := IsOpenImmersion.of_isLocalization a'
  let _ : IsOpenImmersion c := by
    dsimp only [c, physicalDegreeOneChart]
    infer_instance
  let _ : IsOpenImmersion e := by
    change IsOpenImmersion (g ≫ c)
    infer_instance
  have hp : c ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R Q)) :=
    physicalDegreeOneChart_over_base J a ha
  have eh : e ≫ p = b := by
    change (g ≫ c) ≫ p = b
    rw [Category.assoc, hp]
    dsimp only [g, b]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq R Q S]
  have hc : c.opensRange = Proj.basicOpen (grade J) (monomialDegreeOne ha) := by
    dsimp only [c, physicalDegreeOneChart]
    exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)
  let DQ : (Spec (CommRingCat.of Q)).Opens := PrimeSpectrum.basicOpen a'
  have hg : g.opensRange = DQ := by
    apply SetLike.coe_injective
    change Set.range (PrimeSpectrum.comap (algebraMap Q S)) =
      (PrimeSpectrum.basicOpen a' : Set (PrimeSpectrum Q))
    exact PrimeSpectrum.localization_away_comap_range S a'
  have hpre : c ⁻¹ᵁ (p ⁻¹ᵁ D) = DQ := by
    have h := Scheme.Hom.comp_preimage c p D
    rw [hp, SpecMap_preimage_basicOpen, CommRingCat.ofHom_apply] at h
    exact h.symm
  have hle : p ⁻¹ᵁ D ≤ c.opensRange :=
    (actual_rees_coeff_basic_open_le_degree_one J a ha).trans hc.ge
  have hb : b.opensRange = D :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) a
  have hRange : p ⁻¹ᵁ b.opensRange = e.opensRange := by
    change p ⁻¹ᵁ b.opensRange = (g ≫ c).opensRange
    rw [hb, Scheme.Hom.opensRange_comp, hg, ← hpre,
      Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hle]
  exact IsOpenImmersion.isPullback (𝟙 _) e b p (eh.trans (Category.id_comp b).symm) hRange

theorem actual_affine_rees_restrict_basic_open_isIso (ha : a ∈ J) :
    IsIso ((Proj.toSpecCoeff (R := R) (grade J)) ∣_ PrimeSpectrum.basicOpen a) := by
  let p := Proj.toSpecCoeff (R := R) (grade J)
  let b := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))
  let h := (actual_affine_rees_principal_off_center_cartesian J a ha).flip
  have he : h.isoPullback.hom ≫ pullback.snd p b = 𝟙 _ := h.isoPullback_hom_snd
  let _ : IsIso (pullback.snd p b) := by
    rw [← h.isoPullback.inv_hom_id_assoc (pullback.snd p b), he]
    infer_instance
  have hIso : IsIso (p ∣_ b.opensRange) :=
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictOpensRange p b)).mpr inferInstance
  let D : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen a
  have hb : b.opensRange = D :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) a
  exact Eq.mp (congrArg (fun O : (Spec (CommRingCat.of R)).Opens => IsIso (p ∣_ O)) hb) hIso
end
end BiranII.AffineReesPrincipalOffCenter
