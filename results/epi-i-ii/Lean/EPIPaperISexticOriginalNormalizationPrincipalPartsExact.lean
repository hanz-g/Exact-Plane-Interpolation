import EPIPaperISexticOriginalNormalizationPrincipalPartsArrow

/-! The actual normalization-to-rational arrow is monic, verified on the
affine basis of the actual original Q. Its actual cokernel short complex
is consequently short exact in additive sheaves. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev Q := LiteralSexticQuotientProj K

set_option backward.isDefEq.respectTransparency false in
private theorem originalNormalizationGammaToFunctionField_injective_affine
    (U : (Q K).Opens) (hAff : IsAffineOpen U) (hU : genericPoint (Q K) ∈ U) :
    Function.Injective (literalOriginalAbsNormalizationToFunctionField K U hU) := by
  let G := Spec (Q K).functionField
  let g := literalOriginalQGenericEmbedding K
  let hTop : (⊤ : G.Opens) = g ⁻¹ᵁ U :=
    (literalOriginalQGenericEmbedding_preimage K U hU).symm
  let i : (⊤ : G.Opens) ⟶ g ⁻¹ᵁ U := homOfLE hTop.le
  let e := Scheme.ΓSpecIso (Q K).functionField
  let _ : IsIso (G.presheaf.map i.op) := by
    have hi : i = eqToHom hTop := Subsingleton.elim _ _
    rw [hi]
    exact CategoryTheory.Functor.map_isIso G.presheaf (eqToHom hTop).op
  have hconst : Function.Injective (literalOriginalAbsGenericSectionsToField K U hU) := by
    change Function.Injective (G.presheaf.map i.op ≫ e.hom)
    exact (ConcreteCategory.bijective_of_isIso e.hom).1.comp
      (ConcreteCategory.bijective_of_isIso (G.presheaf.map i.op)).1
  exact hconst.comp (literalOriginalAbsNormalizationAppToGeneric_injective K U hAff)

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationToCurveRational_app_injective_affine
    (U : (Q K).Opens) (hAff : IsAffineOpen U) (hU : genericPoint (Q K) ∈ U) :
    Function.Injective ((originalNormalizationToCurveRationalSheaf K).hom.app (op U)) := by
  let f := (originalNormalizationToCurveRationalSheaf K).hom.app (op U)
  let r := eqToHom (originalCurveRationalSheaf_obj_of_generic_mem K U hU)
  let γ := literalOriginalAbsNormalizationToFunctionField K U hU
  have h (a : (originalNormalizationAdditiveStructurePushforward K).obj.obj (op U)) :
      r (f a) = γ a :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (originalNormalizationToCurveRationalSheaf_app K U hU)) a
  intro a b hEq
  exact originalNormalizationGammaToFunctionField_injective_affine K U hAff hU
    ((h a).symm.trans ((congrArg (fun z => r z) hEq).trans (h b)))

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationToCurveRationalSheaf_mono :
    Mono (originalNormalizationToCurveRationalSheaf K) := by
  let B := originalNormalizationAdditiveStructurePushforward K
  let C := originalCurveRationalSheaf K
  let f := originalNormalizationToCurveRationalSheaf K
  constructor
  intro F a b h
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro s
  refine TopCat.Presheaf.section_ext B U.unop (a.hom.app U s) (b.hom.app U s) ?_
  intro x hx
  obtain ⟨W, hAffW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset hx
  have hηW : genericPoint (Q K) ∈ W :=
    ((genericPoint_spec (Q K)).mem_open_set_iff W.isOpen).mpr ⟨x, ⟨Set.mem_univ x, hxW⟩⟩
  let i : U ⟶ op W := (homOfLE hWU).op
  let t := F.obj.map i s
  have he : a.hom.app (op W) ≫ f.hom.app (op W) =
      b.hom.app (op W) ≫ f.hom.app (op W) :=
    congrArg (fun c : F ⟶ C => c.hom.app (op W)) h
  have hw : a.hom.app (op W) t = b.hom.app (op W) t :=
    originalNormalizationToCurveRational_app_injective_affine K W hAffW hηW
      (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom he) t)
  have ha : B.obj.map i (a.hom.app U s) = a.hom.app (op W) t :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (a.hom.naturality i)).symm s
  have hb : B.obj.map i (b.hom.app U s) = b.hom.app (op W) t :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (b.hom.naturality i)).symm s
  have hrest := ha.trans (hw.trans hb.symm)
  exact (TopCat.Presheaf.germ_res_apply' B.obj i x hxW (a.hom.app U s)).symm.trans
    ((congrArg (fun u => TopCat.Presheaf.germ B.obj W x hxW u) hrest).trans
      (TopCat.Presheaf.germ_res_apply' B.obj i x hxW (b.hom.app U s)))

abbrev originalNormalizationPrincipalPartsSequence :
    ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} (Q K)) :=
  ShortComplex.cokernelSequence (originalNormalizationToCurveRationalSheaf K)

theorem originalNormalizationPrincipalPartsSequence_shortExact :
    (originalNormalizationPrincipalPartsSequence K).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.cokernelSequence_exact (originalNormalizationToCurveRationalSheaf K))
    (originalNormalizationToCurveRationalSheaf_mono K) (inferInstanceAs
      (Epi (cokernel.π (originalNormalizationToCurveRationalSheaf K))))

end EPIPaperISexticProj
