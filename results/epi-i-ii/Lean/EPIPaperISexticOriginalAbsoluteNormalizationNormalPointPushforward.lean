import EPIPaperISexticOriginalAbsoluteNormalizationNormalPointGerm
import EPIPaperISexticOriginalAbsoluteNormalizationPushforwardInjective

noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private theorem originalGamma_injective_on_affine
    (W : (LiteralSexticQuotientProj K).Opens) (hAffine : IsAffineOpen W)
    (hη : genericPoint (LiteralSexticQuotientProj K) ∈ W) :
    Function.Injective (literalOriginalAbsNormalizationToFunctionField K W hη) := by
  let X := LiteralSexticQuotientProj K
  let G := Spec X.functionField
  let g := literalOriginalQGenericEmbedding K
  let T := g ⁻¹ᵁ W
  let hT : T = ⊤ := literalOriginalQGenericEmbedding_preimage K W hη
  let e : Γ(G, T) ≅ Γ(G, ⊤) := G.presheaf.mapIso (eqToIso hT.symm).op
  let r := Scheme.ΓSpecIso X.functionField
  have hh : literalOriginalAbsGenericSectionsToField K W hη = (e ≪≫ r).hom := by
    change G.presheaf.map (homOfLE hT.ge).op ≫ r.hom =
      G.presheaf.map (eqToIso hT.symm).hom.op ≫ r.hom
    exact congrArg (fun f : (⊤ : G.Opens) ⟶ T => G.presheaf.map f.op ≫ r.hom)
      (Subsingleton.elim _ _)
  have hR : Function.Injective (literalOriginalAbsGenericSectionsToField K W hη) :=
    (congrArg (fun f : Γ(G, T) ⟶ X.functionField => Function.Injective f) hh).mpr
      (e ≪≫ r).commRingCatIsoToRingEquiv.injective
  have hN : Function.Injective (literalOriginalAbsNormalizationAppToGeneric K W) :=
    literalOriginalAbsNormalizationAppToGeneric_injective K W hAffine
  exact hR.comp hN

theorem originalAbsoluteNormalization_normalPointPushforwardStalkMap_surjective
    (y : LiteralSexticQuotientProj K)
    (hNormal : IsIntegrallyClosed ((LiteralSexticQuotientProj K).presheaf.stalk y)) :
    Function.Surjective (literalOriginalAbsNormalizationPushforwardStalkMap K y) := by
  let X := LiteralSexticQuotientProj K
  let N := literalOriginalAbsoluteNormalization K
  let n := literalOriginalAbsoluteNormalizationToQ K
  let P := literalOriginalAbsNormalizationPushforward K
  intro s
  obtain ⟨U, hyU, hAffU, b, hb⟩ :=
    TopCat.Presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens P y s
  have hηU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨y, ⟨Set.mem_univ y, hyU⟩⟩
  obtain ⟨W, hAffW, hyW, hWU, hηW, a, ha⟩ :=
    originalAbsoluteNormalization_normalPointSection_exists_affineGerm K y hNormal U hAffU hyU hηU b
  let u : W ⟶ U := homOfLE hWU
  let bW : Γ(N, n ⁻¹ᵁ W) := P.map u.op b
  have hγres : literalOriginalAbsNormalizationToFunctionField K W hηW bW =
      literalOriginalAbsNormalizationToFunctionField K U hηU b :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (literalOriginalAbsNormalizationToFunctionField_restrict K hWU hηU hηW)) b
  have hγgerm : literalOriginalAbsNormalizationToFunctionField K W hηW (n.app W a) =
      X.presheaf.germ W (genericPoint X) hηW a :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (literalOriginalAbsNormalizationToFunctionField_germ K W hηW)) a
  have hEq : n.app W a = bW :=
    originalGamma_injective_on_affine K W hAffW hηW (hγgerm.trans (ha.trans hγres.symm))
  refine ⟨X.presheaf.germ W y hyW a, ?_⟩
  exact (EPIPaperISexticProj.originalNormalizationPushforwardStalkMap_germ_apply K W y hyW a).trans
    ((congrArg (fun c => P.germ W y hyW c) hEq).trans
      ((P.germ_res_apply u y hyW b).trans hb))

theorem originalAbsoluteNormalization_normalPointPushforwardStalkMap_bijective
    (y : LiteralSexticQuotientProj K)
    (hNormal : IsIntegrallyClosed ((LiteralSexticQuotientProj K).presheaf.stalk y)) :
    Function.Bijective (literalOriginalAbsNormalizationPushforwardStalkMap K y).hom :=
  ⟨originalAbsoluteNormalization_pushforwardStalkMap_injective K y,
    originalAbsoluteNormalization_normalPointPushforwardStalkMap_surjective K y hNormal⟩

end EPIPaperISexticProj
