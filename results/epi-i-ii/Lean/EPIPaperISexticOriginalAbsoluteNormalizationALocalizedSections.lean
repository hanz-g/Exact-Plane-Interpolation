import TauCeti.AlgebraicGeometry.Scheme.Opens
import EPIPaperISexticOriginalAbsoluteNormalizationALocalizedArrow

/-! Canonical section pullbacks over the original A distinguished opens,
with the exact original awayMap. No Cartesian claim is presumed here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] (r : AffineImageRing K)

abbrev originalNormalizationAwayBaseRing :=
  CommRingCat.of (Localization.Away r)

abbrev originalNormalizationAwaySourceRing :=
  CommRingCat.of (Localization.Away (actualImageFactorRing K r))

def originalNormalizationAwayRingMap :
    originalNormalizationAwayBaseRing K r ⟶ originalNormalizationAwaySourceRing K r :=
  CommRingCat.ofHom (Localization.awayMap (actualImageFactorRing K) r)

def originalNormalizationAwayBaseInclusion :
    Spec (originalNormalizationAwayBaseRing K r) ⟶ LiteralSexticQuotientProj K :=
  Spec.map (CommRingCat.ofHom (algebraMap (AffineImageRing K) (Localization.Away r))) ≫
    originalY0SpecInclusion K

instance originalNormalizationAwayBaseInclusion_isOpenImmersion :
    IsOpenImmersion (originalNormalizationAwayBaseInclusion K r) := by
  unfold originalNormalizationAwayBaseInclusion
  let _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (AffineImageRing K) (Localization.Away r)))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (AffineImageRing K)) r
  infer_instance

def originalNormalizationAwayBaseOpen : (LiteralSexticQuotientProj K).Opens :=
  originalNormalizationAwayBaseInclusion K r ''ᵁ ⊤

theorem originalNormalizationAwaySection_over :
    literalOriginalNormalizationADistinguished K r ≫ literalOriginalAbsoluteNormalizationToQ K =
      Spec.map (originalNormalizationAwayRingMap K r) ≫ originalNormalizationAwayBaseInclusion K r :=
  (literalOriginalNormalizationADistinguished_over K r).trans
    (Category.assoc (Spec.map (originalNormalizationAwayRingMap K r))
      (Spec.map (CommRingCat.ofHom (algebraMap (AffineImageRing K) (Localization.Away r))))
      (originalY0SpecInclusion K))

omit [CharZero K] in
private theorem originalNormalizationAwayBase_top_le :
    ⊤ ≤ (originalNormalizationAwayBaseInclusion K r) ⁻¹ᵁ originalNormalizationAwayBaseOpen K r :=
  (Scheme.Hom.preimage_image_eq (originalNormalizationAwayBaseInclusion K r) ⊤).ge

private theorem originalNormalizationAwaySource_top_le :
    ⊤ ≤ (literalOriginalNormalizationADistinguished K r) ⁻¹ᵁ
      ((literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ originalNormalizationAwayBaseOpen K r) := by
  let i := literalOriginalNormalizationADistinguished K r
  let n := literalOriginalAbsoluteNormalizationToQ K
  let f := Spec.map (originalNormalizationAwayRingMap K r)
  let j := originalNormalizationAwayBaseInclusion K r
  let U := originalNormalizationAwayBaseOpen K r
  have hpre : (i ≫ n) ⁻¹ᵁ U = (f ≫ j) ⁻¹ᵁ U :=
    congrArg (fun a => a ⁻¹ᵁ U) (originalNormalizationAwaySection_over K r)
  have ht : (j ⁻¹ᵁ U) = ⊤ := top_unique (originalNormalizationAwayBase_top_le K r)
  change ⊤ ≤ i ⁻¹ᵁ (n ⁻¹ᵁ U)
  rw [← Scheme.Hom.comp_preimage, hpre, Scheme.Hom.comp_preimage, ht]
  simp

def originalNormalizationAwayBaseSections :
    Γ(LiteralSexticQuotientProj K, originalNormalizationAwayBaseOpen K r) ⟶
      originalNormalizationAwayBaseRing K r :=
  (originalNormalizationAwayBaseInclusion K r).appLE _ ⊤
    (originalNormalizationAwayBase_top_le K r) ≫
      (Scheme.ΓSpecIso (originalNormalizationAwayBaseRing K r)).hom

def originalNormalizationAwaySourceSections :
    Γ(literalOriginalAbsoluteNormalization K,
      (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ originalNormalizationAwayBaseOpen K r) ⟶
        originalNormalizationAwaySourceRing K r :=
  (literalOriginalNormalizationADistinguished K r).appLE _ ⊤
    (originalNormalizationAwaySource_top_le K r) ≫
      (Scheme.ΓSpecIso (originalNormalizationAwaySourceRing K r)).hom

theorem originalNormalizationAwaySections_square :
    (literalOriginalAbsoluteNormalizationToQ K).app (originalNormalizationAwayBaseOpen K r) ≫
      originalNormalizationAwaySourceSections K r =
        originalNormalizationAwayBaseSections K r ≫ originalNormalizationAwayRingMap K r := by
  let n := literalOriginalAbsoluteNormalizationToQ K
  let W := originalNormalizationAwayBaseOpen K r
  let i := literalOriginalNormalizationADistinguished K r
  let j := originalNormalizationAwayBaseInclusion K r
  let ρ := originalNormalizationAwayRingMap K r
  let f := Spec.map ρ
  let hi := originalNormalizationAwaySource_top_le K r
  let hj := originalNormalizationAwayBase_top_le K r
  let hf : (⊤ : (Spec (originalNormalizationAwaySourceRing K r)).Opens) ≤
      f ⁻¹ᵁ (⊤ : (Spec (originalNormalizationAwayBaseRing K r)).Opens) := by simp
  let qA := (Scheme.ΓSpecIso (originalNormalizationAwayBaseRing K r)).hom
  let qB := (Scheme.ΓSpecIso (originalNormalizationAwaySourceRing K r)).hom
  have hLeft : n.app W ≫ i.appLE (n ⁻¹ᵁ W) ⊤ hi = (i ≫ n).appLE W ⊤ hi :=
    (Scheme.Hom.comp_appLE i n W ⊤ hi).symm
  have hMid := Scheme.Hom.congr_appLE _
        (originalNormalizationAwaySection_over K r) W ⊤ hi (hf.trans (f.preimage_mono hj))
  have hRight : j.appLE W ⊤ hj ≫ f.appTop =
      (f ≫ j).appLE W ⊤ (hf.trans (f.preimage_mono hj)) :=
    Scheme.Hom.appLE_comp_appLE f j W ⊤ ⊤ hj hf
  have hs : n.app W ≫ i.appLE (n ⁻¹ᵁ W) ⊤ hi = j.appLE W ⊤ hj ≫ f.appTop :=
    hLeft.trans (hMid.trans hRight.symm)
  have hρ : f.appTop ≫ qB = qA ≫ ρ :=
    Scheme.ΓSpecIso_naturality ρ
  change n.app W ≫ (i.appLE (n ⁻¹ᵁ W) ⊤ hi ≫ qB) =
    (j.appLE W ⊤ hj ≫ qA) ≫ ρ
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun m => m ≫ qB) hs).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun m => j.appLE W ⊤ hj ≫ m) hρ).trans
          (Category.assoc _ _ _).symm)))

end EPIPaperISexticProj
