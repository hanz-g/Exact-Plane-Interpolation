import EPIPaperISexticOriginalNormalizationPrincipalPartsArrow
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! At the generic point of the original Q the actual principal-parts
cokernel vanishes: every field element arises from a germ of O_Q, and the
original n.app followed by gamma at this open is that very germ. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev Q := LiteralSexticQuotientProj K
private abbrev η := genericPoint (Q K)

abbrev originalPrincipalPartsStalkFunctor (y : Q K) :
    TopCat.Sheaf AddCommGrpCat.{u} (Q K) ⥤ AddCommGrpCat.{u} :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} (Q K) ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationToCurveRational_genericStalk_surjective :
    Function.Surjective ((originalPrincipalPartsStalkFunctor K (η K)).map
      (originalNormalizationToCurveRationalSheaf K)) := by
  classical
  let Q₀ := Q K
  let y := η K
  let T := originalPrincipalPartsStalkFunctor K y
  let B := originalNormalizationAdditiveStructurePushforward K
  let G := originalCurveRationalSheaf K
  let f := originalNormalizationToCurveRationalSheaf K
  let e : T.obj G ≅ AddCommGrpCat.of Q₀.functionField :=
    skyscraperPresheafStalkOfSpecializes y (AddCommGrpCat.of Q₀.functionField) specializes_rfl
  intro v
  obtain ⟨U, hyU, a, ha⟩ := TopCat.Presheaf.exists_germ_eq Q₀.presheaf (x := y) (e.hom v)
  let b : B.obj.obj (op U) := (literalOriginalAbsoluteNormalizationToQ K).app U a
  refine ⟨TopCat.Presheaf.germ B.obj U y hyU b, (ConcreteCategory.bijective_of_isIso e.hom).1 ?_⟩
  have h₁ : TopCat.Presheaf.germ B.obj U y hyU ≫ T.map f =
      f.hom.app (op U) ≫ TopCat.Presheaf.germ G.obj U y hyU :=
    TopCat.Presheaf.stalkFunctor_map_germ U y hyU f.hom
  have h₂ : TopCat.Presheaf.germ G.obj U y hyU ≫ e.hom =
      eqToHom (originalCurveRationalSheaf_obj_of_generic_mem K U hyU) :=
    germ_skyscraperPresheafStalkOfSpecializes_hom y (AddCommGrpCat.of Q₀.functionField)
      specializes_rfl U hyU
  have hstep :
      (TopCat.Presheaf.germ B.obj U y hyU ≫ T.map f) ≫ e.hom =
      AddCommGrpCat.ofHom (literalOriginalAbsNormalizationToFunctionField K U hyU).hom.toAddMonoidHom :=
    (congrArg (fun g => g ≫ e.hom) h₁).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun g => f.hom.app (op U) ≫ g) h₂).trans
          (originalNormalizationToCurveRationalSheaf_app K U hyU)))
  have hread : e.hom (T.map f (TopCat.Presheaf.germ B.obj U y hyU b)) =
      (literalOriginalAbsNormalizationToFunctionField K U hyU) b :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hstep) b
  have hγ : (literalOriginalAbsNormalizationToFunctionField K U hyU) b =
      TopCat.Presheaf.germ Q₀.presheaf U y hyU a :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (literalOriginalAbsNormalizationToFunctionField_germ K U hyU)) a
  exact hread.trans (hγ.trans ha)

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationPrincipalParts_genericStalk_isZero :
    IsZero ((originalPrincipalPartsStalkFunctor K (η K)).obj
      (originalNormalizationPrincipalPartsSheaf K)) := by
  let T := originalPrincipalPartsStalkFunctor K (η K)
  let f := originalNormalizationToCurveRationalSheaf K
  have := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  let _ : T.Additive := CategoryTheory.Functor.additive_of_preservesBinaryBiproducts T
  let _ : Epi (T.map f) :=
    (AddCommGrpCat.epi_iff_surjective _).2
      (originalNormalizationToCurveRational_genericStalk_surjective K)
  exact (isZero_zero AddCommGrpCat.{u}).of_iso
    (PreservesCokernel.iso T f ≪≫ cokernel.ofEpi (T.map f))

theorem originalNormalizationPrincipalParts_global_section_vanishes_near_generic
    (s : (originalNormalizationPrincipalPartsSheaf K).obj.obj (op ⊤)) :
    ∃ (V : (Q K).Opens) (_ : η K ∈ V),
      (originalNormalizationPrincipalPartsSheaf K).obj.map (homOfLE (le_top : V ≤ ⊤)).op s = 0 := by
  let P := (originalNormalizationPrincipalPartsSheaf K).obj
  let y := η K
  have htop : y ∈ (⊤ : (Q K).Opens) := by trivial
  let S : AddCommGrpCat.{u} := TopCat.Presheaf.stalk P y
  have hzero : IsZero S := originalNormalizationPrincipalParts_genericStalk_isZero K
  have h0 : Subsingleton (↑S : Type u) := AddCommGrpCat.isZero_iff_subsingleton.mp hzero
  have hg : TopCat.Presheaf.germ P ⊤ y htop s = TopCat.Presheaf.germ P ⊤ y htop 0 :=
    h0.elim _ _
  obtain ⟨V, hyV, i, j, h⟩ := TopCat.Presheaf.germ_eq P y htop htop s 0 hg
  have hi : i = homOfLE (le_top : V ≤ ⊤) := Subsingleton.elim _ _
  have h' := (congrArg (fun f : V ⟶ (⊤ : (Q K).Opens) => P.map f.op s) hi).symm.trans h
  have hj : (AddCommGrpCat.Hom.hom (P.map j.op)) 0 = 0 :=
    (AddCommGrpCat.Hom.hom (P.map j.op)).map_zero
  exact ⟨V, hyV, h'.trans hj⟩

end EPIPaperISexticProj
