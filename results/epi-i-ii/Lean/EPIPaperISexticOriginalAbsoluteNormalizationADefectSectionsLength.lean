import EPIPaperISexticOriginalAbsoluteNormalizationADefectTilde
import EPIPaperISexticOriginalANormalizationAffineLength
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-! The affine section module of the actual restricted normalization defect
is the original normalization ring modulo the range of its actual affine
image ring. This identifies its length; no global Euler characteristic. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj

open E0AlgebraicSpecialization
open scoped OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

set_option backward.isDefEq.respectTransparency false in
theorem originalSpecModuleΓ_smul {R : CommRingCat.{u}} (M : (Spec R).Modules)
    (a : R) (x : M.val.obj (op ⊤)) :
    ((((moduleSpecΓFunctor (R := R)).obj M).smul a).asHom).hom x =
      (((M.val.obj (op ⊤)).smul ((Scheme.ΓSpecIso R).inv a)).asHom).hom x := by
  let I : IsInitial (op (⊤ : (Spec R).Opens)) := initialOpOfTerminal isTerminalTop
  let P := M.val.obj (op ⊤)
  let c := (Scheme.ΓSpecIso R).inv a
  have h : I.to (op ⊤) = 𝟙 _ := Subsingleton.elim _ _
  have hscale : ((Spec R).ringCatSheaf.obj.map (I.to (op ⊤))) c = c := by
    rw [h, CategoryTheory.Functor.map_id]
    rfl
  change ((P.smul (((Spec R).ringCatSheaf.obj.map (I.to (op ⊤))) c)).asHom).hom x =
    ((P.smul c).asHom).hom x
  exact congrArg (fun t => ((P.smul t).asHom).hom x) hscale

set_option backward.isDefEq.respectTransparency false in
private theorem originalSpecModuleΓ_map_apply {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (a : M ⟶ N)
    (x : (moduleSpecΓFunctor (R := R)).obj M) :
    ((moduleSpecΓFunctor (R := R)).map a).hom x = (a.val.app (op ⊤)).hom x := by
  unfold moduleSpecΓFunctor modulesSpecToSheaf
  rfl

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev aBase := CommRingCat.of (AffineImageRing K)
private abbrev aSource := CommRingCat.of (SrcA K)
private abbrev aBaseOpen := (originalY0SpecInclusion K) ''ᵁ ⊤
private abbrev aSourceOpen :=
  (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ aBaseOpen K
private abbrev aΓ := moduleSpecΓFunctor (R := aBase K)
private abbrev aRingMap := CommRingCat.ofHom (actualImageFactorRing K)

private def originalAUnitTopRingIso :
    Γ(LiteralSexticQuotientProj K, aBaseOpen K) ≅ aBase K :=
  (originalY0SpecInclusion K).appIso ⊤ ≪≫ Scheme.ΓSpecIso (aBase K)

private def originalAPushforwardTopRingIso :
    Γ(literalOriginalAbsoluteNormalization K, aSourceOpen K) ≅ aSource K :=
  originalNormalizationAPushforwardRingAppIso K ⊤ ≪≫ Scheme.ΓSpecIso (aSource K)

omit [IsAlgClosed K] in
private theorem originalATopRingSquare :
    (literalOriginalAbsoluteNormalizationToQ K).app (aBaseOpen K) ≫
      (originalAPushforwardTopRingIso K).hom =
      (originalAUnitTopRingIso K).hom ≫ aRingMap K := by
  let n := literalOriginalAbsoluteNormalizationToQ K
  let j := originalY0SpecInclusion K
  let f := Spec.map (aRingMap K)
  let p := (originalNormalizationAPushforwardRingAppIso K ⊤).hom
  let qB := (Scheme.ΓSpecIso (aSource K)).hom
  let qR := (Scheme.ΓSpecIso (aBase K)).hom
  let v := (j.appIso ⊤).hom
  change n.app (aBaseOpen K) ≫ (p ≫ qB) = (v ≫ qR) ≫ aRingMap K
  have h₁ : n.app (aBaseOpen K) ≫ p = v ≫ f.appTop :=
    originalNormalizationAPushforwardRingAppIso_square K ⊤
  have h₂ : f.appTop ≫ qB = qR ≫ aRingMap K :=
    Scheme.ΓSpecIso_naturality (aRingMap K)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun m => m ≫ qB) h₁).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun m => v ≫ m) h₂).trans (Category.assoc _ _ _).symm)))

set_option backward.isDefEq.respectTransparency false in
private def originalAUnitTopModuleIso :
    (aΓ K).obj (originalNormalizationARestrictedUnit K) ≅
      ModuleCat.of (AffineImageRing K) (AffineImageRing K) := by
  let e := originalAUnitTopRingIso K
  let M := originalNormalizationARestrictedUnit K
  refine ModuleCat.isoMk
    ((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).mapIso e) ?_
  intro a
  ext (x : Γ(LiteralSexticQuotientProj K, aBaseOpen K))
  change a * e.hom x = e.hom (((((aΓ K).obj M).smul a).asHom).hom x)
  rw [originalSpecModuleΓ_smul M a x]
  change a * e.hom x = e.hom (e.inv a * x)
  have h : e.hom (e.inv a) = a := by
    change (e.inv ≫ e.hom) a = a
    rw [Iso.inv_hom_id]
    rfl
  exact (congrArg (fun b : aBase K => b * e.hom x) h).symm.trans
    (e.hom.hom.map_mul _ _).symm

set_option backward.isDefEq.respectTransparency false in
private def originalAPushforwardTopModuleIso :
    (aΓ K).obj (originalNormalizationAPushforwardRestricted K) ≅
      ModuleCat.of (AffineImageRing K) (SrcA K) := by
  let e := originalAPushforwardTopRingIso K
  let d := originalAUnitTopRingIso K
  let M := originalNormalizationAPushforwardRestricted K
  let n := literalOriginalAbsoluteNormalizationToQ K
  let ρ := actualImageFactorRing K
  refine ModuleCat.isoMk
    ((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).mapIso e) ?_
  intro a
  ext (x : Γ(literalOriginalAbsoluteNormalization K, aSourceOpen K))
  change ρ a * e.hom x = e.hom (((((aΓ K).obj M).smul a).asHom).hom x)
  rw [originalSpecModuleΓ_smul M a x]
  change ρ a * e.hom x = e.hom (n.app (aBaseOpen K) (d.inv a) * x)
  have hd : d.hom (d.inv a) = a := by
    change (d.inv ≫ d.hom) a = a
    rw [Iso.inv_hom_id]
    rfl
  have h : e.hom (n.app (aBaseOpen K) (d.inv a)) = ρ (d.hom (d.inv a)) :=
    DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (originalATopRingSquare K)) (d.inv a)
  exact (congrArg (fun b : SrcA K => b * e.hom x) (h.trans (congrArg (fun b => ρ b) hd))).symm.trans
    (e.hom.hom.map_mul _ _).symm

private abbrev originalAAffineModuleArrow :
    ModuleCat.of (AffineImageRing K) (AffineImageRing K) ⟶
      ModuleCat.of (AffineImageRing K) (SrcA K) :=
  ModuleCat.ofHom (Algebra.linearMap (AffineImageRing K) (SrcA K))

set_option backward.isDefEq.respectTransparency false in
omit [IsAlgClosed K] in
private theorem originalAAffineModuleSquare :
    (aΓ K).map (originalNormalizationARestrictedArrow K) ≫
      (originalAPushforwardTopModuleIso K).hom =
      (originalAUnitTopModuleIso K).hom ≫ originalAAffineModuleArrow K := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let n := literalOriginalAbsoluteNormalizationToQ K
  let e := originalAPushforwardTopRingIso K
  let d := originalAUnitTopRingIso K
  let a := originalNormalizationARestrictedArrow K
  let g := (aΓ K).map a
  let eM := (originalAPushforwardTopModuleIso K).hom
  let dM := (originalAUnitTopModuleIso K).hom
  let b := originalAAffineModuleArrow K
  have he (y : (aΓ K).obj (originalNormalizationAPushforwardRestricted K)) :
      eM.hom y = e.hom y := by
    unfold eM originalAPushforwardTopModuleIso
    rw [ModuleCat.isoMk_hom]
    rfl
  have hd : dM.hom x = d.hom x := by
    unfold dM originalAUnitTopModuleIso
    rw [ModuleCat.isoMk_hom]
    rfl
  have hg : g.hom x = (a.val.app (op ⊤)).hom x := originalSpecModuleΓ_map_apply a x
  have ha : (a.val.app (op ⊤)).hom x = n.app (aBaseOpen K) x :=
    literalOriginalAbsNormalizationModuleArrow_app K (aBaseOpen K) x
  have hb : e.hom (n.app (aBaseOpen K) x) = actualImageFactorRing K (d.hom x) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (originalATopRingSquare K)) x
  have hL : (g ≫ eM).hom x = eM.hom (g.hom x) := ModuleCat.comp_apply g eM x
  have hR : (dM ≫ b).hom x = actualImageFactorRing K (d.hom x) :=
    (ModuleCat.comp_apply dM b x).trans (congrArg (fun r => actualImageFactorRing K r) hd)
  exact hL.trans ((he _).trans ((congrArg (fun y => e.hom y) (hg.trans ha)).trans (hb.trans hR.symm)))

/-- The genuine sections of the restricted cokernel, with the same affine
image-ring scalar action as the separately certified affine normalization
range quotient. -/
def originalNormalizationADefectSectionsIsoRangeQuotient :
    (moduleSpecΓFunctor (R := CommRingCat.of (AffineImageRing K))).obj
        (originalNormalizationARestrictedDefect K) ≅
      ModuleCat.of (AffineImageRing K) (OriginalANormalizationCokernelR K) := by
  let G := aΓ K
  let a := originalNormalizationARestrictedArrow K
  let b := originalAAffineModuleArrow K
  let e : cokernel b ≅ ModuleCat.of (AffineImageRing K) (OriginalANormalizationCokernelR K) :=
    ModuleCat.cokernelIsoRangeQuotient b
  exact originalNormalizationA_defectSectionsCokernelIso K ≪≫
    cokernel.mapIso (G.map a) b (originalAUnitTopModuleIso K)
      (originalAPushforwardTopModuleIso K) (originalAAffineModuleSquare K) ≪≫ e

theorem originalNormalizationADefectSections_length :
    Module.length (AffineImageRing K)
      ((moduleSpecΓFunctor (R := CommRingCat.of (AffineImageRing K))).obj
        (originalNormalizationARestrictedDefect K)) = 10 :=
  (originalNormalizationADefectSectionsIsoRangeQuotient K).toLinearEquiv.length_eq.trans
    (originalANormalizationCokernel_affineLength K)

end EPIPaperISexticProj
