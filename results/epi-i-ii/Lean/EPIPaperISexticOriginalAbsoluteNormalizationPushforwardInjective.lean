import EPIPaperISexticOriginalAbsoluteNormalizationGenericRestrictions

/-! Exact axis-independent injection of the canonical original normalization
stalk map. The unchanged proof uses original generic germs and restrictions. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private theorem originalNormalizationApp_injective_of_hasGeneric
    (W : (LiteralSexticQuotientProj K).Opens)
    (hη : genericPoint (LiteralSexticQuotientProj K) ∈ W) :
    Function.Injective ((literalOriginalAbsoluteNormalizationToQ K).app W) := by
  let X := LiteralSexticQuotientProj K
  let γ := literalOriginalAbsNormalizationToFunctionField K W hη
  have h := literalOriginalAbsNormalizationToFunctionField_germ K W hη
  intro a b hab
  apply germ_injective_of_isIntegral (X := X) (genericPoint X) hη
  have ha := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a
  have hb := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) b
  exact ha.symm.trans ((congrArg (fun c => γ c) hab).trans hb)

theorem originalNormalizationPushforwardStalkMap_germ_apply
    (U : (LiteralSexticQuotientProj K).Opens) (y : LiteralSexticQuotientProj K)
    (hy : y ∈ U) (a : Γ(LiteralSexticQuotientProj K, U)) :
    literalOriginalAbsNormalizationPushforwardStalkMap K y
        ((LiteralSexticQuotientProj K).presheaf.germ U y hy a) =
      (literalOriginalAbsNormalizationPushforward K).germ U y hy
        ((literalOriginalAbsoluteNormalizationToQ K).app U a) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (literalOriginalAbsNormalizationPushforwardStalkMap_germ K U y hy)) a

theorem originalAbsoluteNormalization_pushforwardStalkMap_injective
    (y : LiteralSexticQuotientProj K) :
    Function.Injective (literalOriginalAbsNormalizationPushforwardStalkMap K y) := by
  let X := LiteralSexticQuotientProj K
  let n := literalOriginalAbsoluteNormalizationToQ K
  let P := literalOriginalAbsNormalizationPushforward K
  intro s t heq
  obtain ⟨U, hyU, _, a, rfl⟩ :=
    TopCat.Presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens X.presheaf y s
  obtain ⟨V, hyV, _, b, rfl⟩ :=
    TopCat.Presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens X.presheaf y t
  have h' : P.germ U y hyU (n.app U a) = P.germ V y hyV (n.app V b) :=
    (originalNormalizationPushforwardStalkMap_germ_apply K U y hyU a).symm.trans
      (heq.trans (originalNormalizationPushforwardStalkMap_germ_apply K V y hyV b))
  obtain ⟨W, hyW, _, hWU, hWV, hW⟩ :=
    TopCat.Presheaf.germ_eq_of_isBasis X.isBasis_affineOpens P y hyU hyV h'
  have hηW : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨y, ⟨Set.mem_univ y, hyW⟩⟩
  let u : W ⟶ U := homOfLE hWU
  let v : W ⟶ V := homOfLE hWV
  have hun : X.presheaf.map u.op ≫ n.app W = n.app U ≫ P.map u.op :=
    n.c.naturality u.op
  have hvn : X.presheaf.map v.op ≫ n.app W = n.app V ≫ P.map v.op :=
    n.c.naturality v.op
  have hu := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hun) a
  have hv := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hvn) b
  have hres : X.presheaf.map u.op a = X.presheaf.map v.op b :=
    originalNormalizationApp_injective_of_hasGeneric K W hηW
      (hu.trans (hW.trans hv.symm))
  exact (X.presheaf.germ_res_apply u y hyW a).symm.trans
    ((congrArg (fun c => X.presheaf.germ W y hyW c) hres).trans
      (X.presheaf.germ_res_apply v y hyW b))

end EPIPaperISexticProj
