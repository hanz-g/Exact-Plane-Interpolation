import EPIPaperISexticOriginalAbsoluteNormalizationAxisPushforwardBijective
import EPIPaperISexticOriginalQGlobalNonregularLocus
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The actual O_Q-module normalization arrow and its global cokernel. The last two results
concern the ring-stalk arrow; they do not identify the support of the module cokernel without
the additive-stalk comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj

open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- The actual pushforward of the structure sheaf as an O_Y-module. -/
private def normalizationModulePushforwardOf {X Y : Scheme.{u}} (f : X ⟶ Y) :
    SheafOfModules.{u} Y.ringCatSheaf :=
  (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).obj
    (SheafOfModules.unit X.ringCatSheaf)

private def normalizationModuleComponentOf {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opensᵒᵖ) :
    (SheafOfModules.unit.{u} Y.ringCatSheaf).val.obj U ⟶
      (normalizationModulePushforwardOf f).val.obj U := by
  refine ModuleCat.ofHom
    (X := (SheafOfModules.unit.{u} Y.ringCatSheaf).val.obj U)
    (Y := (normalizationModulePushforwardOf f).val.obj U)
    { toFun := fun a => f.app U.unop a
      map_add' := fun a b => (f.app U.unop).hom.map_add a b
      map_smul' := ?_ }
  intro r a
  let R : CommRingCat := Γ(Y, U.unop)
  let S : CommRingCat := Γ(X, f ⁻¹ᵁ U.unop)
  let h : R →+* S := (f.app U.unop).hom
  let mulR : R → R → R := fun r a => r * a
  let mulS : S → S → S := fun b c => b * c
  change h (mulR r a) = mulS (h r) (h a)
  exact h.map_mul r a

private theorem normalizationModuleComponentOf_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opensᵒᵖ) (a : Γ(Y, U.unop)) :
    (normalizationModuleComponentOf f U).hom a = f.app U.unop a := by
  unfold normalizationModuleComponentOf
  rfl

private def normalizationModuleArrowOf {X Y : Scheme.{u}} (f : X ⟶ Y) :
    SheafOfModules.unit.{u} Y.ringCatSheaf ⟶ normalizationModulePushforwardOf f := by
  refine ⟨{ app := normalizationModuleComponentOf f, naturality := ?_ }⟩
  intro U V i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (normalizationModuleComponentOf f V).hom (Y.presheaf.map i a) =
    X.presheaf.map ((Opens.map f.base).map i.unop).op
      ((normalizationModuleComponentOf f U).hom a)
  have hLeft := normalizationModuleComponentOf_apply f V (Y.presheaf.map i a)
  have hRight := normalizationModuleComponentOf_apply f U a
  have hNat := DFunLike.congr_fun
    (congrArg (fun k : Γ(Y, U.unop) ⟶ Γ(X, f ⁻¹ᵁ V.unop) => k.hom)
      (f.c.naturality i)) a
  exact hLeft.trans (hNat.trans (congrArg (fun b : Γ(X, f ⁻¹ᵁ U.unop) =>
    X.presheaf.map ((Opens.map f.base).map i.unop).op b) hRight.symm))

private theorem normalizationModuleArrowOf_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opensᵒᵖ) (a : Γ(Y, U.unop)) :
    ((normalizationModuleArrowOf f).val.app U).hom a = f.app U.unop a := by
  unfold normalizationModuleArrowOf
  exact normalizationModuleComponentOf_apply f U a

variable (K : Type u) [Field K]

abbrev literalOriginalAbsNormalizedModulePushforward : (LiteralSexticQuotientProj K).Modules :=
  normalizationModulePushforwardOf (literalOriginalAbsoluteNormalizationToQ K)

/-- The O_Q-linear arrow induced by the fixed original normalization n. -/
def literalOriginalAbsNormalizationModuleArrow :
    (SheafOfModules.unit (LiteralSexticQuotientProj K).ringCatSheaf :
      (LiteralSexticQuotientProj K).Modules) ⟶
      literalOriginalAbsNormalizedModulePushforward K :=
  normalizationModuleArrowOf (literalOriginalAbsoluteNormalizationToQ K)

theorem literalOriginalAbsNormalizationModuleArrow_app
    (U : (LiteralSexticQuotientProj K).Opens) (a : Γ(LiteralSexticQuotientProj K, U)) :
    ((literalOriginalAbsNormalizationModuleArrow K).val.app (Opposite.op U)).hom a =
      (literalOriginalAbsoluteNormalizationToQ K).app U a :=
  normalizationModuleArrowOf_apply (literalOriginalAbsoluteNormalizationToQ K) (op U) a

/-- The global normalization defect in the genuine abelian category of O_Q-modules. -/
def literalOriginalAbsNormalizationDefect : (LiteralSexticQuotientProj K).Modules :=
  cokernel (literalOriginalAbsNormalizationModuleArrow K)

abbrev literalOriginalAbsNormalizationDefectπ :
    literalOriginalAbsNormalizedModulePushforward K ⟶
      literalOriginalAbsNormalizationDefect K :=
  cokernel.π (literalOriginalAbsNormalizationModuleArrow K)

private def normalizationCategoryZero {C : Type u} [Category C] [HasZeroMorphisms C]
    (A B : C) : A ⟶ B := 0

theorem literalOriginalAbsNormalizationDefect_condition :
    literalOriginalAbsNormalizationModuleArrow K ≫
      literalOriginalAbsNormalizationDefectπ K =
        normalizationCategoryZero (C := (LiteralSexticQuotientProj K).Modules)
          (SheafOfModules.unit (LiteralSexticQuotientProj K).ringCatSheaf)
          (literalOriginalAbsNormalizationDefect K) :=
  cokernel.condition (literalOriginalAbsNormalizationModuleArrow K)

variable [CharZero K]

/-- The ring-stalk arrow of the same n is bijective at every point outside A. -/
theorem originalNormalizationOffY0StalkMap_bijective (y : LiteralSexticQuotientProj K)
    (hy : y ∉ literalSexticQuotientY0Open K) :
    Function.Bijective (literalOriginalAbsNormalizationPushforwardStalkMap K y) := by
  rcases (originalQOffY0_iff_two_parameter_images K y).mp hy with rfl | rfl
  · exact originalAbsoluteNormalization_axisPushforwardStalkMap_bijective K false
  · exact originalAbsoluteNormalization_axisPushforwardStalkMap_bijective K true

theorem originalNormalizationRingStalkDefect_subset_Y0 :
    {y : LiteralSexticQuotientProj K |
      ¬ Function.Bijective (literalOriginalAbsNormalizationPushforwardStalkMap K y)} ⊆
      (literalSexticQuotientY0Open K : Set (LiteralSexticQuotientProj K)) := by
  intro y hy
  by_contra hyA
  exact hy (originalNormalizationOffY0StalkMap_bijective K y hyA)

end EPIPaperISexticProj
