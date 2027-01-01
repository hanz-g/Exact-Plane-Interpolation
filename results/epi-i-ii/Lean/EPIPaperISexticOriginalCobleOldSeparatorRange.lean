import EPIPaperISexticOriginalCobleOldSeparatorSections

/-! Identify the actual localized Spec arrow with the actual open
under the canonical old-chart section equivalence. This is the
overlap between the topological atlas and its local equations. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero
open scoped AlgebraicGeometry

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K)

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev U := originalCobleOldReesAffineOpen K t
private abbrev B := CommRingCat.of (OriginalCobleOldReesChartRing K t)
private abbrev d : B K t := algebraMap (Poly₂ K) (OriginalCobleOldReesChartRing K t) s
private abbrev c := originalCobleOldSeparatorSection K t s
private abbrev a := originalCobleOldReesAffineToGlued K t
private abbrev W := (originalCobleOldSeparatorAffineOpen K t s).val
attribute [local instance] originalCobleOldReesAffineToGlued_isOpenImmersion

theorem originalCobleOldSeparatorAffineOpen_preimage :
    (a K t) ⁻¹ᵁ W K t s = PrimeSpectrum.basicOpen (d K t s) := by
  let h : ⊤ ≤ (a K t) ⁻¹ᵁ (U K t).val := ((a K t).preimage_image_eq ⊤).ge
  let e := (Scheme.ΓSpecIso (B K t)).commRingCatIsoToRingEquiv
  let f := (a K t).appLE (U K t).val ⊤ h
  have h₀ : e (f.hom (c K t s)) = d K t s := by
    change (originalCobleOldReesBaseSections K t).hom (c K t s) = d K t s
    exact (congrArg (fun q : Γ(Y K,(U K t).val) →+* B K t => q (c K t s))
      (originalCobleOldSeparatorBaseEquiv_hom K t)).symm.trans
      ((originalCobleOldSeparatorBaseEquiv K t).apply_symm_apply (d K t s))
  have h₁ : f.hom (c K t s) = e.symm (d K t s) :=
    e.injective (h₀.trans (e.apply_symm_apply (d K t s)).symm)
  have h₂ : (Spec (B K t)).basicOpen (f.hom (c K t s)) = (a K t) ⁻¹ᵁ W K t s :=
    (Scheme.basicOpen_appLE (a K t) ⊤ (U K t).val h (c K t s)).trans (top_inf_eq _)
  exact h₂.symm.trans ((congrArg (fun z : Γ(Spec (B K t),⊤) =>
    (Spec (B K t)).basicOpen z) h₁).trans (basicOpen_eq_of_affine (R := B K t) (d K t s)))

theorem originalCobleOldSeparatorAffineOpen_range :
    (Spec.map (CommRingCat.ofHom
        (algebraMap (B K t) (Localization.Away (d K t s)))) ≫ a K t).opensRange =
      W K t s := by
  let L := CommRingCat.of (Localization.Away (d K t s))
  let ℓ : Spec L ⟶ Spec (B K t) :=
    Spec.map (CommRingCat.ofHom (algebraMap (B K t) L))
  let _ : IsOpenImmersion ℓ :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := B K t) (d K t s)
  have hℓ : ℓ.opensRange = PrimeSpectrum.basicOpen (d K t s) :=
    Scheme.Hom.opensRange_localizationAway (R := B K t) (d K t s)
  have ha : (a K t).opensRange = (U K t).val := (a K t).image_top_eq_opensRange.symm
  have hW : W K t s ≤ (U K t).val := (Y K).basicOpen_le (c K t s)
  change (ℓ ≫ a K t).opensRange = W K t s
  calc
    _ = (a K t) ''ᵁ ℓ.opensRange := Scheme.Hom.opensRange_comp ℓ (a K t)
    _ = (a K t) ''ᵁ ((a K t) ⁻¹ᵁ W K t s) := congrArg (fun V => (a K t) ''ᵁ V)
      (hℓ.trans (originalCobleOldSeparatorAffineOpen_preimage K t s).symm)
    _ = (a K t).opensRange ⊓ W K t s :=
      (a K t).image_preimage_eq_opensRange_inf (W K t s)
    _ = _ := (congrArg (fun V => V ⊓ W K t s) ha).trans (inf_eq_right.mpr hW)

end EPIPaperISexticProj.E0AlgebraicSpecialization
