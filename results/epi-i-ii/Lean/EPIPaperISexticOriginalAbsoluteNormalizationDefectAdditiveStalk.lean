import EPIPaperISexticOriginalAbsoluteNormalizationGlobalDefect
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Topology.Sheaves.Sheafify

/-! The additive stalk of the actual sheaf cokernel is the cokernel of
the additive stalk map of the same original O_Q-module morphism. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private def moduleCokernelViaSheafification {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) :
    cokernel φ ≅
      (PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.obj)).obj
        (cokernel ((Scheme.Modules.toPresheafOfModules X).map φ)) := by
  let P := Scheme.Modules.toPresheafOfModules X
  let L : X.PresheafOfModules ⥤ X.Modules :=
    PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.obj)
  let d : L ⊣ P := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
  let _ : L.IsLeftAdjoint := d.isLeftAdjoint
  let _ : IsIso d.counit := by
    change IsIso (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)).counit
    infer_instance
  let eM := asIso (d.counit.app M)
  let eN := asIso (d.counit.app N)
  have h : L.map (P.map φ) ≫ eN.hom = eM.hom ≫ φ :=
    d.counit.naturality φ
  exact ((PreservesCokernel.iso L (P.map φ)) ≪≫
    cokernel.mapIso (L.map (P.map φ)) φ eM eN h).symm

/-- Compute the additive stalk of an actual scheme-module cokernel without
assuming that forgetting to additive *presheaves* preserves sheaf cokernels. -/
def originalSchemeModuleCokernelAdditiveStalkIso {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) (y : X) :
    ((Scheme.Modules.toPresheaf X).obj (cokernel φ)).stalk y ≅
      cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
        ((Scheme.Modules.toPresheaf X).map φ)) := by
  let P := Scheme.Modules.toPresheafOfModules X
  let E := Scheme.Modules.toPresheaf X
  let A := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  let T := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y
  let J := Opens.grothendieckTopology (X : TopCat.{u})
  let L : X.PresheafOfModules ⥤ X.Modules :=
    PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.obj)
  let W := cokernel (P.map φ)
  let τ : L ⋙ E ≅ A ⋙ presheafToSheaf J AddCommGrpCat.{u} ⋙ sheafToPresheaf J AddCommGrpCat.{u} :=
    PresheafOfModules.sheafificationCompForgetCompToPresheaf.{u} (𝟙 X.ringCatSheaf.obj)
  let e₀ : cokernel φ ≅ L.obj W := moduleCokernelViaSheafification φ
  let e₁ := T.mapIso (E.mapIso e₀)
  let e₂ := T.mapIso (τ.app W)
  let _ : IsIso (T.map (CategoryTheory.toSheafify J (A.obj W))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{u} (A.obj W)
  let e₃ := (asIso (T.map (CategoryTheory.toSheafify J (A.obj W)))).symm
  let e₄ := PreservesCokernel.iso (A ⋙ T) (P.map φ)
  exact e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄

variable (K : Type u) [Field K]

/-- The preceding comparison for the original normalization defect, with
the exact module arrow whose app was already checked against n.app. -/
def literalOriginalNormalizationDefect_additiveStalkIso
    (y : LiteralSexticQuotientProj K) :
    ((Scheme.Modules.toPresheaf (LiteralSexticQuotientProj K)).obj
      (literalOriginalAbsNormalizationDefect K)).stalk y ≅
      cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
        ((Scheme.Modules.toPresheaf (LiteralSexticQuotientProj K)).map
          (literalOriginalAbsNormalizationModuleArrow K))) :=
  originalSchemeModuleCokernelAdditiveStalkIso (literalOriginalAbsNormalizationModuleArrow K) y

end EPIPaperISexticProj
