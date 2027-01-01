import EPIPaperISexticOriginalAbsoluteNormalizationDefectGlobalSections

/-! Compare the real global K action from Q→Spec K with the K-subaction
of the actual original affine R-module of normalization defect sections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable (K : Type u) [Field K] [CharZero K]

private abbrev QQ := LiteralSexticQuotientProj K
private abbrev RR := CommRingCat.of (AffineImageRing K)
private abbrev DD := literalOriginalAbsNormalizationDefect K
private abbrev jA := originalY0SpecInclusion K
private abbrev WA := (jA K) ''ᵁ ⊤
private abbrev MM := originalNormalizationARestrictedDefect K
private abbrev gA := moduleSpecΓFunctor (R := RR K)

def originalNormalizationDefectGlobalCoefficientHom : K →+* Γ(QQ K, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (originalY0CoefficientStructure K).appTop).hom

abbrev OriginalNormalizationDefectGlobalSections : Type u := Γ(DD K, ⊤)

namespace OriginalNormalizationDefectGlobalActions

scoped instance : Module K (OriginalNormalizationDefectGlobalSections K) :=
  Module.compHom (OriginalNormalizationDefectGlobalSections K)
    (originalNormalizationDefectGlobalCoefficientHom K)

end OriginalNormalizationDefectGlobalActions

open scoped OriginalNormalizationDefectGlobalActions

omit [CharZero K] in
theorem originalNormalizationDefect_globalCoefficient_toA :
    CommRingCat.ofHom (originalNormalizationDefectGlobalCoefficientHom K) ≫ (jA K).appTop =
      CommRingCat.ofHom (algebraMap K (AffineImageRing K)) ≫ (Scheme.ΓSpecIso (RR K)).inv := by
  let R := RR K
  let k := CommRingCat.of K
  let ρ : k ⟶ R := CommRingCat.ofHom (algebraMap K (AffineImageRing K))
  let j := jA K
  let t := originalY0CoefficientStructure K
  change ((Scheme.ΓSpecIso k).inv ≫ t.appTop) ≫ j.appTop = ρ ≫ (Scheme.ΓSpecIso R).inv
  have hProj : j ≫ t = Spec.map ρ := originalY0SpecInclusion_overCoeff K
  have hΓ : t.appTop ≫ j.appTop = (Spec.map ρ).appTop :=
    (Scheme.Hom.comp_appTop j t).symm.trans (congrArg (fun f => f.appTop) hProj)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => (Scheme.ΓSpecIso k).inv ≫ f) hΓ).trans
      (Scheme.ΓSpecIso_inv_naturality ρ).symm)

omit [CharZero K] in
private theorem originalNormalizationDefect_AImage :
    WA K = literalSexticQuotientY0Open K := by
  let j := originalY0SpecInclusion K
  have hr : j.opensRange = literalSexticQuotientY0Open K := by
    unfold j originalY0SpecInclusion
    exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans
      (literalSexticQuotientY0Open K).opensRange_ι
  exact (Scheme.Hom.image_top_eq_opensRange j).trans hr

omit [CharZero K] in
private theorem originalNormalizationDefect_ARestriction_appIso :
    (QQ K).presheaf.map
      (homOfLE (show WA K ≤ (⊤ : (QQ K).Opens) from le_top)).op ≫
        ((jA K).appIso ⊤).hom =
      (jA K).appTop := by
  let j := jA K
  let hi : WA K ≤ (⊤ : (QQ K).Opens) := le_top
  let hpre := (j.preimage_image_eq (⊤ : (Spec (RR K)).Opens)).ge
  have h := j.map_appLE hpre (homOfLE hi).op
  rw [j.appIso_hom']
  exact h.trans j.appLE_eq_app

/-- The same restriction of the original global sections to the original
A image, followed by the native restriction-sheaf top section comparison. -/
def originalNormalizationDefect_globalToAffineTopHom :
    Γ(DD K, ⊤) ⟶ Γ(MM K, ⊤) :=
  (DD K).presheaf.map (homOfLE (show WA K ≤ (⊤ : (QQ K).Opens) from le_top)).op ≫
    ((DD K).restrictAppIso (jA K) ⊤).inv

set_option backward.isDefEq.respectTransparency false in
omit [CharZero K] in
theorem originalNormalizationDefect_globalToAffineTop_smul
    (a : K) (s : OriginalNormalizationDefectGlobalSections K) :
    originalNormalizationDefect_globalToAffineTopHom K (a • s) =
      (((((gA K).obj (MM K)).smul (algebraMap K (AffineImageRing K) a)).asHom).hom)
        (originalNormalizationDefect_globalToAffineTopHom K s) := by
  let D := DD K
  let j := jA K
  let i : WA K ⟶ (⊤ : (QQ K).Opens) := homOfLE le_top
  let r := originalNormalizationDefectGlobalCoefficientHom K a
  let d := D.restrictAppIso j ⊤
  let b := D.presheaf.map i.op s
  let c := (QQ K).presheaf.map i.op r
  have hres := Scheme.Modules.map_smul D i r s
  have haread : (j.appIso ⊤).hom c = (j.appTop) r :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (originalNormalizationDefect_ARestriction_appIso K)) r
  have hCoeff : (j.appTop) r =
      (Scheme.ΓSpecIso (RR K)).inv (algebraMap K (AffineImageRing K) a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (originalNormalizationDefect_globalCoefficient_toA K)) a
  have hsmul :
      d.inv (c • b) = (j.appIso ⊤).hom c • d.inv b :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (Scheme.Modules.smul_restrictAppIso_inv j D ⊤ c)) b
  let rA := algebraMap K (AffineImageRing K) a
  let P := (gA K).obj (MM K)
  change d.inv (D.presheaf.map i.op (r • s)) = ((P.smul rA).asHom).hom (d.inv b)
  have hΓ : ((P.smul rA).asHom).hom (d.inv b) =
      (Scheme.ΓSpecIso (RR K)).inv rA • d.inv b :=
    EPIPaperISexticProj.originalSpecModuleΓ_smul (MM K) rA (d.inv b)
  exact (congrArg (fun z => d.inv z) hres).trans
    (hsmul.trans ((congrArg (fun z => z • d.inv b) (haread.trans hCoeff)).trans hΓ.symm))

variable [IsAlgClosed K]

theorem originalNormalizationDefect_globalToAffineTop_bijective :
    Function.Bijective (originalNormalizationDefect_globalToAffineTopHom K) := by
  let D := DD K
  let j := jA K
  have hA : Function.Bijective
      (D.presheaf.map (homOfLE (show literalSexticQuotientY0Open K ≤ ⊤ from le_top)).op) :=
    originalNormalizationDefect_globalRestrictionToA_bijective K
  have hW : Function.Bijective
      (D.presheaf.map (homOfLE (show WA K ≤ ⊤ from le_top)).op) :=
    Eq.mp (congrArg (fun U : (QQ K).Opens => Function.Bijective
      (D.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op))
      (originalNormalizationDefect_AImage K).symm) hA
  exact (ConcreteCategory.bijective_of_isIso ((DD K).restrictAppIso j ⊤).inv).comp hW

end EPIPaperISexticProj
