import EPIPaperISexticOriginalNormalizationRationalPushforwardH1

/-! The actual additive n_*𝒪_N maps to the generic rational-function
skyscraper on the original Q by its verified maps γ_U. The cokernel
is the actual candidate for principal parts; not a claim of Γ-surjectivity. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

abbrev originalNormalizationAdditiveStructurePushforward :
    TopCat.Sheaf AddCommGrpCat.{u} (LiteralSexticQuotientProj K) :=
  (SheafOfModules.toSheaf.{u} (LiteralSexticQuotientProj K).ringCatSheaf).obj
    (literalOriginalAbsNormalizedModulePushforward K)

private abbrev origQ := LiteralSexticQuotientProj K
private abbrev origη := genericPoint (origQ K)
private abbrev origGField := AddCommGrpCat.of (origQ K).functionField
private abbrev origB := originalNormalizationAdditiveStructurePushforward K

def originalCurveRationalSheaf :
    TopCat.Sheaf AddCommGrpCat.{u} (LiteralSexticQuotientProj K) := by
  classical
  exact skyscraperSheaf (origη K) (origGField K)

private def origNormalizationGammaToAdditiveField
    (U : (origQ K).Opens) (hU : origη K ∈ U) :
    (origB K).obj.obj (op U) ⟶ origGField K :=
  AddCommGrpCat.ofHom (literalOriginalAbsNormalizationToFunctionField K U hU).hom.toAddMonoidHom

set_option backward.isDefEq.respectTransparency false in
private def origNormalizationGammaFieldCocone :
    Cocone ((OpenNhds.inclusion (origη K)).op ⋙ (origB K).obj) :=
  Cocone.mk (origGField K)
    { app := fun U => origNormalizationGammaToAdditiveField K U.unop.1 U.unop.2
      naturality := by
        intro U V i
        let hVU : V.unop.1 ≤ U.unop.1 :=
          leOfHom ((OpenNhds.inclusion (origη K)).map i.unop)
        apply AddCommGrpCat.ext
        intro a
        change (literalOriginalAbsNormalizationToFunctionField K V.unop.1 V.unop.2)
            ((literalOriginalAbsoluteNormalization K).presheaf.map
              (homOfLE ((literalOriginalAbsoluteNormalizationToQ K).preimage_mono hVU)).op a) =
          (literalOriginalAbsNormalizationToFunctionField K U.unop.1 U.unop.2) a
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
          (literalOriginalAbsNormalizationToFunctionField_restrict K hVU U.unop.2 V.unop.2)) a }

private def origNormalizationGammaStalkToField :
    TopCat.Presheaf.stalk (origB K).obj (origη K) ⟶ origGField K :=
  colimit.desc _ (origNormalizationGammaFieldCocone K)

private theorem origNormalizationGammaStalkToField_germ
    (U : (origQ K).Opens) (hU : origη K ∈ U) :
    TopCat.Presheaf.germ (origB K).obj U (origη K) hU ≫ origNormalizationGammaStalkToField K =
      origNormalizationGammaToAdditiveField K U hU :=
  colimit.ι_desc (origNormalizationGammaFieldCocone K) (op ⟨U, hU⟩)

def originalNormalizationToCurveRationalSheaf :
    originalNormalizationAdditiveStructurePushforward K ⟶ originalCurveRationalSheaf K := by
  classical
  exact ⟨StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf
    (origη K) (origNormalizationGammaStalkToField K)⟩

theorem originalCurveRationalSheaf_obj_of_generic_mem
    (U : (origQ K).Opens) (hU : origη K ∈ U) :
    (originalCurveRationalSheaf K).obj.obj (op U) = origGField K := by
  classical
  change (if origη K ∈ U then origGField K else terminal _) = _
  exact ite_eq_left hU

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationToCurveRationalSheaf_app
    (U : (origQ K).Opens) (hU : origη K ∈ U) :
    (originalNormalizationToCurveRationalSheaf K).hom.app (op U) ≫
        eqToHom (originalCurveRationalSheaf_obj_of_generic_mem K U hU) =
      AddCommGrpCat.ofHom (literalOriginalAbsNormalizationToFunctionField K U hU).hom.toAddMonoidHom := by
  classical
  change (StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf
      (origη K) (origNormalizationGammaStalkToField K)).app (op U) ≫ _ = _
  rw [StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf_app, dite_eq_left hU]
  have he : eqToHom (ite_eq_left hU).symm ≫
      eqToHom (originalCurveRationalSheaf_obj_of_generic_mem K U hU) = 𝟙 (origGField K) := by
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  rw [Category.assoc, Category.assoc, he, Category.comp_id]
  exact origNormalizationGammaStalkToField_germ K U hU

def originalNormalizationPrincipalPartsSheaf :
    TopCat.Sheaf AddCommGrpCat.{u} (LiteralSexticQuotientProj K) :=
  cokernel (originalNormalizationToCurveRationalSheaf K)

theorem originalCurveRationalSheaf_H1_subsingleton :
    Subsingleton ((originalCurveRationalSheaf K).H 1) := by
  classical
  let _ : TopCat.Sheaf.IsFlasque (originalCurveRationalSheaf K) :=
    isFlasque_skyscraperSheaf_of_hasZeroObject (origη K) (origGField K)
  exact originalTopCatFlasque_H1_subsingleton (originalCurveRationalSheaf K)

end EPIPaperISexticProj
