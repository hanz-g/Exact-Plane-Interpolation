import EPIPaperISexticOriginalAbsoluteNormalizationALocalizedSections

/-! Both A squares are Cartesian for the actual normalization. Hence the
canonical localized section maps already read-back are ring isomorphisms. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] literalOriginalNormalizationADistinguished_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K]

instance literalOriginalNormalizationAChart_isOpenImmersion :
    IsOpenImmersion (literalOriginalNormalizationAChart K) := by
  let s := literalSourceChartInclusion K 0
  let e := literalOriginalAbsoluteNormalizationIsoSource K
  have hs : IsOpenImmersion s := literalSourceChartInclusion_isOpenImmersion K 0
  let _ : IsIso e.inv := e.isIso_inv
  have he : IsOpenImmersion e.inv := IsOpenImmersion.of_isIso e.inv
  change IsOpenImmersion (s ≫ e.inv)
  exact @IsOpenImmersion.comp _ _ _ s e.inv hs he

private theorem originalNormalizationAChart_range :
    (literalOriginalNormalizationAChart K).opensRange =
      (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ literalSexticQuotientY0Open K := by
  let s := literalSourceChartInclusion K 0
  let F := literalSexticOriginalToQuotient K
  let e := literalOriginalAbsoluteNormalizationIsoSource K
  let n := literalOriginalAbsoluteNormalizationToQ K
  let U := literalSexticQuotientY0Open K
  let _ : IsOpenImmersion s := literalSourceChartInclusion_isOpenImmersion K 0
  have hs : s.opensRange = F ⁻¹ᵁ U := by
    change (Proj.awayι (grade K) (forms K 0) (forms_grade K 0)
      (by decide : 0 < (6 : ℕ))).opensRange = literalOriginalAbsStdSourceOpen K 0
    exact (Proj.opensRange_awayι (grade K) (forms K 0) (forms_grade K 0)
      (by decide : 0 < (6 : ℕ))).trans (literalOriginalAbsStdSourceOpen_eq K 0).symm
  change (s ≫ e.inv).opensRange = n ⁻¹ᵁ U
  exact (Scheme.Hom.opensRange_comp s e.inv).trans
    ((Scheme.Hom.inv_image e s.opensRange).trans
      ((congrArg (fun V => e.hom ⁻¹ᵁ V) hs).trans
        ((Scheme.Hom.comp_preimage e.hom F U).symm.trans
          (congrArg (fun q => q ⁻¹ᵁ U) (literalOriginalAbsoluteNormalizationIsoSource_over K)))))

theorem literalOriginalNormalizationAChart_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (actualImageFactorRing K)))
      (literalOriginalNormalizationAChart K) (originalY0SpecInclusion K)
      (literalOriginalAbsoluteNormalizationToQ K) := by
  have hj : (originalY0SpecInclusion K).opensRange = literalSexticQuotientY0Open K := by
    unfold originalY0SpecInclusion
    exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans
      (literalSexticQuotientY0Open K).opensRange_ι
  apply IsOpenImmersion.isPullback
  · exact literalOriginalNormalizationAChart_over K
  · rw [hj]
    exact (originalNormalizationAChart_range K).symm

variable (r : AffineImageRing K)

theorem originalNormalizationADistinguished_range :
    (literalOriginalNormalizationADistinguished K r).opensRange =
      (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ originalNormalizationAwayBaseOpen K r := by
  let a := literalOriginalNormalizationADistinguished K r
  let s := literalOriginalNormalizationAChart K
  let j := originalY0SpecInclusion K
  let n := literalOriginalAbsoluteNormalizationToQ K
  let f := Spec.map (CommRingCat.ofHom (actualImageFactorRing K))
  let q := literalOriginalADenseSourceChart K r
  let p := Spec.map (CommRingCat.ofHom (algebraMap (AffineImageRing K) (Localization.Away r)))
  let V : (Spec (CommRingCat.of (AffineImageRing K))).Opens := PrimeSpectrum.basicOpen r
  let U := originalNormalizationAwayBaseOpen K r
  let _ : IsOpenImmersion q := literalOriginalADenseSourceChart_isOpenImmersion K r
  let _ : IsOpenImmersion s := literalOriginalNormalizationAChart_isOpenImmersion K
  let _ : IsOpenImmersion p :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (AffineImageRing K)) r
  have hA : a = q ≫ s :=
    Category.assoc q (literalSourceChartInclusion K 0)
      (literalOriginalAbsoluteNormalizationIsoSource K).inv
  have hp : p.opensRange = V :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (AffineImageRing K)) r
  have hU : U = j ''ᵁ V := by
    change (p ≫ j) ''ᵁ ⊤ = j ''ᵁ V
    exact (Scheme.Hom.image_top_eq_opensRange (p ≫ j)).trans
      ((Scheme.Hom.opensRange_comp p j).trans (congrArg (fun V' => j ''ᵁ V') hp))
  have hq : q.opensRange = f ⁻¹ᵁ V :=
    (literalOriginalADenseSourceChart_opensRange K r).trans
      (SpecMap_preimage_basicOpen (CommRingCat.ofHom (actualImageFactorRing K)) r).symm
  have hpb : s ''ᵁ f ⁻¹ᵁ V = n ⁻¹ᵁ j ''ᵁ V :=
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (literalOriginalNormalizationAChart_isPullback K) V
  have haRange : a.opensRange = (q ≫ s).opensRange := by
    apply Opens.ext
    change Set.range a = Set.range (q ≫ s)
    rw [hA]
  exact haRange.trans
    ((Scheme.Hom.opensRange_comp q s).trans
      ((congrArg (fun V' => s ''ᵁ V') hq).trans
        (hpb.trans (congrArg (fun W => n ⁻¹ᵁ W) hU.symm))))

theorem originalNormalizationAwaySection_isPullback :
    IsPullback (Spec.map (originalNormalizationAwayRingMap K r))
      (literalOriginalNormalizationADistinguished K r) (originalNormalizationAwayBaseInclusion K r)
      (literalOriginalAbsoluteNormalizationToQ K) := by
  apply IsOpenImmersion.isPullback
  · exact originalNormalizationAwaySection_over K r
  · rw [← Scheme.Hom.image_top_eq_opensRange]
    exact (originalNormalizationADistinguished_range K r).symm

private def topSectionIsoFromImage {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (U : Y.Opens) (h : f ''ᵁ ⊤ = U) : Γ(Y, U) ≅ Γ(X, ⊤) := by
  subst U
  exact f.appIso ⊤

private theorem topSectionIsoFromImage_hom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (U : Y.Opens) (h : f ''ᵁ ⊤ = U) (e : ⊤ ≤ f ⁻¹ᵁ U) :
    (topSectionIsoFromImage f U h).hom = f.appLE U ⊤ e := by
  subst U
  exact f.appIso_hom' ⊤

private theorem originalNormalizationAwaySource_image_top :
    literalOriginalNormalizationADistinguished K r ''ᵁ ⊤ =
      (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ originalNormalizationAwayBaseOpen K r :=
  (Scheme.Hom.image_top_eq_opensRange (literalOriginalNormalizationADistinguished K r)).trans
    (originalNormalizationADistinguished_range K r)

def originalNormalizationAwaySourceSectionsIso :
    Γ(literalOriginalAbsoluteNormalization K,
      (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ originalNormalizationAwayBaseOpen K r) ≅
        originalNormalizationAwaySourceRing K r :=
  topSectionIsoFromImage (literalOriginalNormalizationADistinguished K r) _
    (originalNormalizationAwaySource_image_top K r) ≪≫
      Scheme.ΓSpecIso (originalNormalizationAwaySourceRing K r)

theorem originalNormalizationAwaySourceSectionsIso_hom :
    (originalNormalizationAwaySourceSectionsIso K r).hom =
      originalNormalizationAwaySourceSections K r := by
  let i := literalOriginalNormalizationADistinguished K r
  let U := (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ originalNormalizationAwayBaseOpen K r
  let h := originalNormalizationAwaySource_image_top K r
  let e : ⊤ ≤ i ⁻¹ᵁ U :=
    (i.preimage_image_eq ⊤).ge.trans (i.preimage_mono h.le)
  let q := (Scheme.ΓSpecIso (originalNormalizationAwaySourceRing K r)).hom
  change (topSectionIsoFromImage i U h).hom ≫ q = i.appLE U ⊤ e ≫ q
  exact congrArg (fun m => m ≫ q) (topSectionIsoFromImage_hom i U h e)

theorem originalNormalizationAwaySourceSections_isIso :
    IsIso (originalNormalizationAwaySourceSections K r) := by
  rw [← originalNormalizationAwaySourceSectionsIso_hom]
  infer_instance

end EPIPaperISexticProj
