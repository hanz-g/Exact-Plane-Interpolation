import EPIPaperISexticOriginalAbsoluteNormalizationModuleSequence
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Forget the actual normalization short exact sequence to additive sheaves
on the same Zariski space. This does not assert exactness on presheaf sections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj

attribute [local instance] MvPolynomial.gradedAlgebra
universe u

abbrev originalSchemeModuleToAdditiveSheaf (X : Scheme.{u}) :
    X.Modules ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  SheafOfModules.toSheaf.{u} X.ringCatSheaf

instance originalSchemeModuleToAdditiveSheaf_preservesZeroMorphisms (X : Scheme.{u}) :
    (originalSchemeModuleToAdditiveSheaf X).PreservesZeroMorphisms :=
  inferInstanceAs ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).PreservesZeroMorphisms)

set_option backward.isDefEq.respectTransparency false in
private theorem originalSchemeModuleToAdditiveSheaf_preservesColimit
    (X : Scheme.{u}) {T : Type} [SmallCategory T] [FinCategory T] (D : T ⥤ X.Modules) :
    PreservesColimit D (originalSchemeModuleToAdditiveSheaf X) := by
  let P := Scheme.Modules.toPresheafOfModules X
  let L : X.PresheafOfModules ⥤ X.Modules :=
    PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.obj)
  let F := originalSchemeModuleToAdditiveSheaf X
  let A := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  let J := Opens.grothendieckTopology (X : TopCat.{u})
  let S := presheafToSheaf J AddCommGrpCat.{u}
  let d : L ⊣ P := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
  let _ : L.IsLeftAdjoint := d.isLeftAdjoint
  let _ : S.IsLeftAdjoint :=
    (CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{u}).isLeftAdjoint
  let τ : L ⋙ F ≅ A ⋙ S :=
    PresheafOfModules.sheafificationCompToSheaf.{u} (𝟙 X.ringCatSheaf.obj)
  let E := D ⋙ P
  let _ : HasColimit E := by
    dsimp [E]
    infer_instance
  let _ : PreservesColimit E (A ⋙ S) := by
    change PreservesColimit E
      (PresheafOfModules.toPresheaf X.ringCatSheaf.obj ⋙ presheafToSheaf J AddCommGrpCat.{u})
    infer_instance
  let _ : PreservesColimit E (L ⋙ F) := preservesColimit_of_natIso E τ.symm
  let c := colimit.cocone E
  have hc : IsColimit c := colimit.isColimit E
  have hL : IsColimit (L.mapCocone c) := isColimitOfPreserves L hc
  have hLF : IsColimit (F.mapCocone (L.mapCocone c)) :=
    isColimitOfPreserves (L ⋙ F) hc
  let _ : PreservesColimit (E ⋙ L) F :=
    preservesColimit_of_preserves_colimit_cocone hL hLF
  let _ : IsIso d.counit := by
    change IsIso (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)).counit
    infer_instance
  let e : E ⋙ L ≅ D :=
    Functor.associator D P L ≪≫ Functor.isoWhiskerLeft D (asIso d.counit) ≪≫ Functor.rightUnitor D
  exact preservesColimit_of_iso_diagram F e

theorem originalSchemeModuleToAdditiveSheaf_preservesFiniteColimits (X : Scheme.{u}) :
    PreservesFiniteColimits (originalSchemeModuleToAdditiveSheaf X) where
  preservesFiniteColimits _ _ _ :=
    ⟨fun {D} => originalSchemeModuleToAdditiveSheaf_preservesColimit X D⟩

variable (K : Type u) [Field K]

abbrev originalNormalizationAdditiveSequence :
    ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} (LiteralSexticQuotientProj K)) :=
  (originalNormalizationModuleSequence K).map
    (originalSchemeModuleToAdditiveSheaf (LiteralSexticQuotientProj K))

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationAdditiveSequence_shortExact :
    (originalNormalizationAdditiveSequence K).ShortExact := by
  let F := originalSchemeModuleToAdditiveSheaf (LiteralSexticQuotientProj K)
  let _ : F.PreservesZeroMorphisms :=
    originalSchemeModuleToAdditiveSheaf_preservesZeroMorphisms (LiteralSexticQuotientProj K)
  let _ : PreservesFiniteLimits F :=
    inferInstanceAs (PreservesFiniteLimits
      (SheafOfModules.toSheaf.{u} (LiteralSexticQuotientProj K).ringCatSheaf))
  let _ : PreservesFiniteColimits F :=
    originalSchemeModuleToAdditiveSheaf_preservesFiniteColimits (LiteralSexticQuotientProj K)
  exact (originalNormalizationModuleSequence_shortExact K).map_of_exact F

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationAdditiveSequence_maps :
    (originalNormalizationAdditiveSequence K).f =
      (originalSchemeModuleToAdditiveSheaf (LiteralSexticQuotientProj K)).map
        (literalOriginalAbsNormalizationModuleArrow K) ∧
    (originalNormalizationAdditiveSequence K).g =
      (originalSchemeModuleToAdditiveSheaf (LiteralSexticQuotientProj K)).map
        (literalOriginalAbsNormalizationDefectπ K) :=
  ⟨rfl, rfl⟩

end EPIPaperISexticProj
