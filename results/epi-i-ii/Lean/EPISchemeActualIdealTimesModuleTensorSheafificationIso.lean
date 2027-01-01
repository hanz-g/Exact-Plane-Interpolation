import EPISchemeActualIdealTimesModuleTensorPresheaf
import EPISchemeActualIdealTimesModuleRawFrameIso
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! Identify the actual product with the sheafification of the actual
sectionwise tensor. Only the presheaf monoidal API is needed: this
expands the official site tensor object, instead of adding a new one. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct

namespace EPI.SchemeActualIdealTimesModule
universe u
variable {Y : Scheme.{u}} (J : Y.IdealSheafData) (M : Y.Modules)

private abbrev PMod (X : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} X.sheaf.obj
private abbrev asP (F : Y.Modules) : PMod Y := F.val
private abbrev B : Y.Modules := (idealTimesModule J M).toSheafOfModules

private abbrev Q := Opens.grothendieckTopology Y

private abbrev tensorP : PMod Y :=
  MonoidalCategory.tensorObj (C := PMod Y) (asP J.sheaf) (asP M)

private abbrev TAb : Y.Opensᵒᵖ ⥤ Ab := (tensorP J M).presheaf

private abbrev BAb : Y.Opensᵒᵖ ⥤ Ab := (asP (B J M)).presheaf

private def fAb : TAb J M ⟶ BAb J M :=
  (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map (tensorPresheafToActualProduct J M)

private abbrev Sh (X : Scheme.{u}) :
    PresheafOfModules.{u} X.ringCatSheaf.obj ⥤ SheafOfModules.{u} X.ringCatSheaf :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

private abbrev HasSubordinateBasis : Prop :=
  ∀ (U : Y.Opens) (x : Y), x ∈ U →
    ∃ (V : Y.Opens), V ≤ U ∧ x ∈ V ∧
      ∃ s : Γ(M,V), Function.Bijective (fun r : Γ(Y,V) => r • s)

/-- The map into the existing sheafified product is injective on any
actual open with a scalar basis of the ambient module, via the strict raw map. -/
theorem tensorPresheafToActualProduct_injective_of_basis (U : Y.Opens) (s : Γ(M,U))
    (hs : Function.Bijective (fun r : Γ(Y,U) => r • s)) :
    Function.Injective ((tensorPresheafToActualProduct J M).app (op U)) := by
  intro x y hxy
  apply (productTensorToRawEquivOfFrame J M U s hs).injective
  apply Subtype.ext
  have hr (z : (asP J.sheaf ⊗ asP M).obj (op U)) :
      ((tensorPresheafToActualProduct J M).app (op U) z).val =
        productTensorToAmbient J M U z := by
    change ((inclusion J M).val.app (op U))
      ((tensorPresheafToActualProduct J M).app (op U) z) = _
    have h₁ := congrArg (fun p : asP J.sheaf ⊗ asP M ⟶ asP M => p.app (op U) z)
      (tensorPresheafToActualProduct_inclusion J M)
    exact h₁.trans (LinearMap.congr_fun (tensorPresheafAmbient_app_hom J M U) z)
  exact (hr x).symm.trans
    ((congrArg (fun z : Γ(B J M,U) => z.val) hxy).trans (hr y))

private theorem factor_locally_injective (hBasis : HasSubordinateBasis M) :
    Presheaf.IsLocallyInjective Q (fAb J M) := by
  let q := fAb J M
  refine ⟨fun {U} x y hxy => ?_⟩
  intro z hz
  obtain ⟨V,hVU,hzV,s,hs⟩ := hBasis U.unop z hz
  let j : V ⟶ U.unop := homOfLE hVU
  refine ⟨V,j,?_,hzV⟩
  change (TAb J M).map j.op x = (TAb J M).map j.op y
  have hiV : Function.Injective (q.app (op V)) :=
    tensorPresheafToActualProduct_injective_of_basis J M V s hs
  apply hiV
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]

private theorem factor_locally_surjective : Presheaf.IsLocallySurjective Q (fAb J M) := by
  refine ⟨fun {U} v => ?_⟩
  obtain ⟨S,hS,hLift⟩ := tensorPresheafToActualProduct_locally_lifts J M U v
  have hCover : S ≤ Presheaf.imageSieve (fAb J M) v := by
    intro V j hj
    obtain ⟨z,hz⟩ := hLift j hj
    exact ⟨z,hz⟩
  exact (Q : GrothendieckTopology Y.Opens).superset_covering hCover hS

private theorem factor_locally_bijective (hBasis : HasSubordinateBasis M) :
    (Q : GrothendieckTopology Y.Opens).W (fAb J M) :=
  (GrothendieckTopology.W_iff_isLocallyBijective Q (fAb J M)).2
    ⟨factor_locally_injective J M hBasis,factor_locally_surjective J M⟩

/-- The canonical comparison, without requiring a scheme monoidal instance.
Its source is Mathlib sheafification applied to the actual sectionwise
tensor of the two original sheaves. -/
def tensorSheafificationComparison :
    (Sh Y).obj (tensorP J M) ⟶ B J M :=
  (Sh Y).map
      (tensorPresheafToActualProduct J M) ≫
    (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).counit.app (B J M)

/-- Rank-one bases on actual subordinate opens make the exact multiplication
an iso; the hypothesis is local, not global freeness or flatness of Γ. -/
theorem isIso_tensorSheafificationComparison
    (hBasis : ∀ (U : Y.Opens) (x : Y), x ∈ U →
      ∃ (V : Y.Opens), V ≤ U ∧ x ∈ V ∧
        ∃ s : Γ(M,V), Function.Bijective (fun r : Γ(Y,V) => r • s)) :
    IsIso (tensorSheafificationComparison J M) := by
  let G := Sh Y
  let q := tensorPresheafToActualProduct J M
  let H := SheafOfModules.toSheaf Y.ringCatSheaf
  have hW : IsIso ((presheafToSheaf (Q : GrothendieckTopology Y.Opens) AddCommGrpCat).map (fAb J M)) :=
    (GrothendieckTopology.W_iff Q (fAb J M)).1 (factor_locally_bijective J M hBasis)
  let _ : IsIso (H.map (G.map q)) := hW
  let _ : IsIso (G.map q) := isIso_of_reflects_iso _ H
  exact IsIso.comp_isIso' (inferInstance : IsIso (G.map q))
    (inferInstance : IsIso
      ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).counit.app (B J M)))

end EPI.SchemeActualIdealTimesModule
