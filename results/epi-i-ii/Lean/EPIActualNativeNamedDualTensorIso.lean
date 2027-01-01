import EPIActualNativeDualTensorPresheaf
import EPIActualOpenNativeDualTensorFrame
import EPIActualOpenNativeCofinalExceptionalFrames
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! The actual native dual-by-tensor comparison on the genuine site.
It sheafifies precisely the pairing whose restrictions and pure tensor
values have already been checked, and uses genuine cofinal frames. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}} (A B : X.Modules)

private abbrev O : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev Q := Opens.grothendieckTopology X

/-- A genuinely framed smaller open exists inside every open around its
chosen point. The frame uses the actual structure sheaf of that open. -/
abbrev HasNativeCofinalFrames : Prop :=
  ∀ (U : X.Opens) (x : X), x ∈ U →
    ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧
      Nonempty (SheafOfModules.unit V.toScheme.ringCatSheaf ≅ A.restrict V.ι)

private abbrev TAb : X.Opensᵒᵖ ⥤ Ab := (nativeDualTensorPresheaf A B).presheaf

private abbrev HAb : X.Opensᵒᵖ ⥤ Ab :=
  (nativeLinearHomModuleSheaf A B).val.presheaf

private def evalAb : TAb A B ⟶ HAb A B :=
  (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (nativeDualTensorPresheafComparison A B)

private theorem evalAb_bijective (U : X.Opens)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ A.restrict U.ι) :
    Function.Bijective ((evalAb A B).app (op U)) := by
  change Function.Bijective (((nativeDualTensorPresheafComparison A B).app (op U)).hom)
  rw [nativeDualTensorPresheafComparison_app]
  exact nativeOpenDualTensorEvaluation_bijective A B U e

private theorem evalAb_locally_injective (h : HasNativeCofinalFrames A) :
    Presheaf.IsLocallyInjective Q (evalAb A B) := by
  let q := evalAb A B
  refine ⟨fun {U} a b hEq => ?_⟩
  intro x hx
  obtain ⟨V, hVU, hxV, ⟨e⟩⟩ := h U.unop x hx
  let f : V ⟶ U.unop := homOfLE hVU
  refine ⟨V, f, ?_, hxV⟩
  change (TAb A B).map f.op a = (TAb A B).map f.op b
  apply (evalAb_bijective A B V e).1
  change q.app (op V) ((TAb A B).map f.op a) = q.app (op V) ((TAb A B).map f.op b)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hEq]

private theorem evalAb_locally_surjective (h : HasNativeCofinalFrames A) :
    Presheaf.IsLocallySurjective Q (evalAb A B) := by
  refine ⟨fun {U} s => ?_⟩
  intro x hx
  obtain ⟨V, hVU, hxV, ⟨e⟩⟩ := h U x hx
  let f : V ⟶ U := homOfLE hVU
  refine ⟨V, f, ?_, hxV⟩
  exact (evalAb_bijective A B V e).2 ((HAb A B).map f.op s)

private abbrev Sh (X : Scheme.{u}) :
    PresheafOfModules.{u} X.ringCatSheaf.obj ⥤ SheafOfModules.{u} X.ringCatSheaf :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

/-- Sheafify the genuine native dual-tensor map. -/
def nativeDualTensorSheafificationComparison :
    (Sh X).obj (nativeDualTensorPresheaf A B) ⟶ nativeLinearHomModuleSheaf A B :=
  (Sh X).map (nativeDualTensorPresheafComparison A B) ≫
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit.app
      (nativeLinearHomModuleSheaf A B)

/-- The canonical genuine comparison is an iso, from local bijectivity
on cofinal native frames (no global trivialization). -/
theorem isIso_nativeDualTensorSheafificationComparison (h : HasNativeCofinalFrames A) :
    IsIso (nativeDualTensorSheafificationComparison A B) := by
  let G := Sh X
  let q := nativeDualTensorPresheafComparison A B
  let H := SheafOfModules.toSheaf X.ringCatSheaf
  have hW : (Q : GrothendieckTopology X.Opens).W (evalAb A B) :=
    (GrothendieckTopology.W_iff_isLocallyBijective Q (evalAb A B)).2
      ⟨evalAb_locally_injective A B h, evalAb_locally_surjective A B h⟩
  have hQ : IsIso ((presheafToSheaf (Q : GrothendieckTopology X.Opens) AddCommGrpCat).map
      (evalAb A B)) := (GrothendieckTopology.W_iff Q (evalAb A B)).1 hW
  let _ : IsIso (H.map (G.map q)) := hQ
  let _ : IsIso (G.map q) := isIso_of_reflects_iso _ H
  let c := TauCeti.SheafOfModules.sheafificationIso X.ringCatSheaf (nativeLinearHomModuleSheaf A B)
  have hc : c.hom =
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit.app
        (nativeLinearHomModuleSheaf A B) :=
    TauCeti.SheafOfModules.sheafificationIso_hom X.ringCatSheaf (nativeLinearHomModuleSheaf A B)
  have hCounit : IsIso
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit.app
        (nativeLinearHomModuleSheaf A B)) := hc ▸ CategoryTheory.Iso.isIso_hom c
  exact IsIso.comp_isIso' (inferInstance : IsIso (G.map q)) hCounit

/-- The actual named site tensor with the genuine native dual is
canonically the genuine native linear-Hom module. -/
def nativeNamedDualTensorIso (h : HasNativeCofinalFrames A) :
    TauCeti.SheafOfModules.tensorProduct X.sheaf B
      (nativeLinearHomModuleSheaf A (O (X := X))) ≅ nativeLinearHomModuleSheaf A B :=
  let _ := isIso_nativeDualTensorSheafificationComparison A B h
  TauCeti.SheafOfModules.tensorProductIso X.sheaf B
      (nativeLinearHomModuleSheaf A (O (X := X))) ≪≫
    asIso (nativeDualTensorSheafificationComparison A B)

end EPI.ActualOpenDualFrame
