import EPIPaperISexticOriginalCobleDVRFirstPhysicalUnitCutFramePrerequisites
import EPIPaperISexticOriginalCobleDVRCanonicalSelectedRadiusReadback

/-! Restriction from the exact original canonical selected affine to
its physical unit cut sends the SAME native section coefficients
through the true localization. Thus the canonical lifted conductor
radius, not just some principal generator, generates the original
first exceptional ideal on the unit-cut affine. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t (1 : Plane K)
private abbrev hd (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K)
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev U (t : actualReesIndex (J K v)) := originalCobleDVRSelectedGluedAffineOpen K v t 1
private abbrev V (t : actualReesIndex (J K v)) (f : B K v t) := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
private abbrev h (t : actualReesIndex (J K v)) (f : B K v t) := original_Coble_DVR_unit_cut_le_selected_chart K v t f
private abbrev E₀ (t : actualReesIndex (J K v)) := originalCobleDVRSelectedSectionsEquiv K v t 1 (U K v t) rfl
private abbrev E₁ (t : actualReesIndex (J K v)) (f : B K v t) := originalCobleDVRCanonicalNativeGammaUnitSections K v t f
private abbrev r (t : actualReesIndex (J K v)) (f : B K v t) := (Y K v).presheaf.map (homOfLE (h K v t f)).op
private abbrev β (t : actualReesIndex (J K v)) := originalCobleDVRReesAwayCoeff K v (d K v t)
private abbrev l₀ (t : actualReesIndex (J K v)) (f : B K v t) : B K v t →+* Localization.Away f := algebraMap _ _

theorem originalCobleDVRCanonicalNativeGammaUnitSections_actual_restriction
    (t : actualReesIndex (J K v)) (f : B K v t) (b : B K v t) :
    (r K v t f).hom ((E₀ K v t).symm b) =
      (E₁ K v t f).hom.hom (l₀ K v t f b) := by
  let B₀ := CommRingCat.of (B K v t)
  let L := CommRingCat.of (Localization.Away f)
  let ℓ : B₀ ⟶ L := CommRingCat.ofHom (l₀ K v t f)
  let a := recoveredCobleDVRNativeSelectedChart K v (d K v t) (hd K v t)
  let l := Spec.map ℓ
  let k := originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f
  let _ : IsOpenImmersion a := recoveredCobleDVRNativeSelectedChart_openImmersion K v (d K v t) (hd K v t)
  let _ : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (R := B₀) f
  let _ : IsOpenImmersion k := IsOpenImmersion.comp l a
  let W := (V K v t f).val
  let U₀ := (U K v t).val
  let eB := Scheme.ΓSpecIso B₀
  let eL := Scheme.ΓSpecIso L
  let hA : (⊤ : (Spec B₀).Opens)≤a⁻¹ᵁ U₀ :=
    recoveredCobleDVRNativeSelectedChart_top_le K v (d K v t) (hd K v t) (U K v t) rfl
  let hW : (⊤ : (Spec L).Opens)≤k⁻¹ᵁ W := (k.preimage_image_eq (⊤ : (Spec L).Opens)).ge
  let hU : (⊤ : (Spec L).Opens)≤k⁻¹ᵁ U₀ := hW.trans (k.preimage_mono (h K v t f))
  let hL : (⊤ : (Spec L).Opens)≤l⁻¹ᵁ (⊤ : (Spec B₀).Opens) := l.preimage_top.ge
  let x := (E₀ K v t).symm b
  have h₀ : r K v t f≫(k.appIso (⊤ : (Spec L).Opens)).hom=k.appLE U₀ ⊤ hU :=
    (congrArg (r K v t f≫·) (k.appIso_hom' (⊤ : (Spec L).Opens))).trans
      (k.map_appLE hW (homOfLE (h K v t f)).op)
  have h₁ : a.appLE U₀ ⊤ hA≫l.appTop=k.appLE U₀ ⊤ hU := by
    have hl : l.appLE (⊤ : (Spec B₀).Opens) ⊤ hL=l.appTop := l.appLE_eq_app
    exact (congrArg (a.appLE U₀ ⊤ hA≫·) hl.symm).trans
      (Scheme.Hom.appLE_comp_appLE l a U₀ ⊤ ⊤ hA hL)
  have hRead : (k.appIso (⊤ : (Spec L).Opens)).hom (r K v t f x)=l.appTop (a.appLE U₀ ⊤ hA x) :=
    ConcreteCategory.congr_hom (h₀.trans h₁.symm) x
  have hNat : l.appTop≫eL.hom=eB.hom≫ℓ := Scheme.ΓSpecIso_naturality ℓ
  have hE : (E₀ K v t) x=eB.hom (a.appLE U₀ ⊤ hA x) :=
    recoveredCobleDVRNativeSelectedSections_apply K v (d K v t) (hd K v t) (U K v t) rfl x
  have hInv : (E₁ K v t f).inv (r K v t f x)=ℓ b := by
    change eL.hom ((k.appIso (⊤ : (Spec L).Opens)).hom (r K v t f x))=ℓ b
    exact (congrArg eL.hom hRead).trans
      ((ConcreteCategory.congr_hom hNat (a.appLE U₀ ⊤ hA x)).trans
        ((congrArg ℓ hE.symm).trans (congrArg ℓ ((E₀ K v t).apply_symm_apply b))))
  exact ((E₁ K v t f).inv_hom_id_apply (r K v t f x)).symm.trans
    (congrArg (E₁ K v t f).hom hInv)

theorem originalCobleDVRCanonicalNativeGammaUnitRadius_generates
    (t : actualReesIndex (J K v)) (f : B K v t) :
    (originalCobleDVRFirstMarkedExceptionalIdeal K v).ideal (V K v t f)=
      Ideal.span (Set.singleton ((E₁ K v t f).hom.hom (l₀ K v t f (β K v t t.val)))) := by
  let M := originalCobleDVRFirstMarkedExceptionalIdeal K v
  let u := originalCobleDVRCanonicalSelectedRadius K v t
  let R := (r K v t f).hom
  have hu := originalCobleDVRCanonicalSelectedRadius_generates K v t
  have hr : R u=(E₁ K v t f).hom.hom (l₀ K v t f (β K v t t.val)) :=
    originalCobleDVRCanonicalNativeGammaUnitSections_actual_restriction K v t f (β K v t t.val)
  exact (M.map_ideal (h K v t f)).symm.trans ((congrArg (Ideal.map R) hu).trans
    ((Ideal.map_span R (Set.singleton u)).trans
      ((congrArg Ideal.span (Set.image_singleton : R '' Set.singleton u=Set.singleton (R u))).trans
        (congrArg (fun z => Ideal.span (Set.singleton z)) hr))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
