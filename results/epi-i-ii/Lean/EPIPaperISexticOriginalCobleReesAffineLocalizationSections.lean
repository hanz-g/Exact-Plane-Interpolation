import EPIPaperISexticOriginalCobleReesAffineLocalizationSquare

/-! Exact Γ-square for the actual puncture inclusion on the actual
old Rees chart and its literal localization, with native affine
section identifications rather than a replacement chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory Opposite BiranII
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleOldReesAffineToGlued_isOpenImmersion
  originalCobleOldReesLocalizedToPuncture_isOpenImmersion

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev V := originalCobleOldReesAffineImage K t
private abbrev j := originalCobleOldPuncturedLeg K
private abbrev a := originalCobleOldReesAffineToGlued K t
private abbrev z := originalCobleOldReesLocalizedToPuncture K t

private theorem oldBaseTopLe : ⊤ ≤ a K t ⁻¹ᵁ V K t :=
  ((a K t).preimage_image_eq ⊤).ge

private theorem oldLocalizedTopLe : ⊤ ≤ z K t ⁻¹ᵁ (j K ⁻¹ᵁ V K t) :=
  ((z K t).preimage_image_eq ⊤).ge.trans
    ((z K t).preimage_mono (originalCobleOldReesLocalized_image K t).le)

def originalCobleOldReesBaseSections :
    Γ(Y K, V K t) ⟶ CommRingCat.of (OriginalCobleOldReesChartRing K t) :=
  (a K t).appLE (V K t) ⊤ (oldBaseTopLe K t) ≫
    (Scheme.ΓSpecIso (CommRingCat.of (OriginalCobleOldReesChartRing K t))).hom

def originalCobleOldReesLocalizedSections :
    Γ((originalCobleOldPuncturedOpen K).toScheme, j K ⁻¹ᵁ V K t) ⟶
      CommRingCat.of (OriginalCobleOldReesChartLocalized K t) :=
  (z K t).appLE (j K ⁻¹ᵁ V K t) ⊤ (oldLocalizedTopLe K t) ≫
    (Scheme.ΓSpecIso (CommRingCat.of (OriginalCobleOldReesChartLocalized K t))).hom

theorem originalCobleOldReesSections_localization_square :
    (j K).app (V K t) ≫ originalCobleOldReesLocalizedSections K t =
      originalCobleOldReesBaseSections K t ≫
        CommRingCat.ofHom (originalCobleOldReesLocalizationMap K t) := by
  let W := V K t
  let ℓ := originalCobleOldReesLocalizationArrow K t
  let ρ := CommRingCat.ofHom (originalCobleOldReesLocalizationMap K t)
  let A := a K t
  let Z := z K t
  let J := j K
  let ha := oldBaseTopLe K t
  let hz := oldLocalizedTopLe K t
  let hℓ : (⊤ : (Spec (CommRingCat.of (OriginalCobleOldReesChartLocalized K t))).Opens) ≤
      ℓ ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of (OriginalCobleOldReesChartRing K t))).Opens) := by simp
  let qA := (Scheme.ΓSpecIso (CommRingCat.of (OriginalCobleOldReesChartRing K t))).hom
  let qB := (Scheme.ΓSpecIso (CommRingCat.of (OriginalCobleOldReesChartLocalized K t))).hom
  have hLeft : J.app W ≫ Z.appLE (J ⁻¹ᵁ W) ⊤ hz = (Z ≫ J).appLE W ⊤ hz :=
    (Scheme.Hom.comp_appLE Z J W ⊤ hz).symm
  have hMid := Scheme.Hom.congr_appLE _
        (originalCobleOldReesLocalizedToPuncture_fac K t) W ⊤ hz (hℓ.trans (ℓ.preimage_mono ha))
  have hRight : A.appLE W ⊤ ha ≫ ℓ.appTop =
      (ℓ ≫ A).appLE W ⊤ (hℓ.trans (ℓ.preimage_mono ha)) :=
    Scheme.Hom.appLE_comp_appLE ℓ A W ⊤ ⊤ ha hℓ
  have hs : J.app W ≫ Z.appLE (J ⁻¹ᵁ W) ⊤ hz = A.appLE W ⊤ ha ≫ ℓ.appTop :=
    hLeft.trans (hMid.trans hRight.symm)
  have hρ : ℓ.appTop ≫ qB = qA ≫ ρ := Scheme.ΓSpecIso_naturality ρ
  change J.app W ≫ (Z.appLE (J ⁻¹ᵁ W) ⊤ hz ≫ qB) =
    (A.appLE W ⊤ ha ≫ qA) ≫ ρ
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun m => m ≫ qB) hs).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun m => A.appLE W ⊤ ha ≫ m) hρ).trans
          (Category.assoc _ _ _).symm)))

private def topIsoFromImage {X T : Scheme.{u}} (f : X ⟶ T) [IsOpenImmersion f]
    (U : T.Opens) (h : f ''ᵁ ⊤ = U) : Γ(T, U) ≅ Γ(X, ⊤) := by
  subst U
  exact f.appIso ⊤

private theorem topIsoFromImage_hom {X T : Scheme.{u}} (f : X ⟶ T) [IsOpenImmersion f]
    (U : T.Opens) (h : f ''ᵁ ⊤ = U) (e : ⊤ ≤ f ⁻¹ᵁ U) :
    (topIsoFromImage f U h).hom = f.appLE U ⊤ e := by
  subst U
  exact f.appIso_hom' ⊤

theorem originalCobleOldReesBaseSections_isIso :
    IsIso (originalCobleOldReesBaseSections K t) := by
  let a0 := a K t
  let q := (Scheme.ΓSpecIso (CommRingCat.of (OriginalCobleOldReesChartRing K t))).hom
  change IsIso (a0.appLE (V K t) ⊤ (oldBaseTopLe K t) ≫ q)
  have h := topIsoFromImage_hom a0 (V K t) rfl (oldBaseTopLe K t)
  rw [← h]
  infer_instance

theorem originalCobleOldReesLocalizedSections_isIso :
    IsIso (originalCobleOldReesLocalizedSections K t) := by
  let z0 := z K t
  let U := j K ⁻¹ᵁ V K t
  let q := (Scheme.ΓSpecIso (CommRingCat.of (OriginalCobleOldReesChartLocalized K t))).hom
  change IsIso (z0.appLE U ⊤ (oldLocalizedTopLe K t) ≫ q)
  rw [← topIsoFromImage_hom z0 U (originalCobleOldReesLocalized_image K t) (oldLocalizedTopLe K t)]
  infer_instance

end EPIPaperISexticProj.E0AlgebraicSpecialization
