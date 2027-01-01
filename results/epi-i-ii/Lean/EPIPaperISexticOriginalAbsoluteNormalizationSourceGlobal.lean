import EPIPaperISexticOriginalAbsoluteNormalizationModuleSequence

/-! The original projective normalization is the already verified binary
Proj, over the same Q. At degree zero this identifies the original global
pullback with the original parameterization, including its arrow. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj

attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalNormalizationSourceGlobalRingIso :
    Γ(Proj (grade K), ⊤) ≅ Γ(literalOriginalAbsoluteNormalization K, ⊤) := by
  let e := literalOriginalAbsoluteNormalizationIsoSource K
  refine ⟨e.hom.appTop, e.inv.appTop, ?_, ?_⟩
  · exact (Scheme.Hom.comp_appTop e.inv e.hom).symm.trans
      ((congrArg (fun q : Proj (grade K) ⟶ Proj (grade K) => q.appTop)
        e.inv_hom_id).trans Scheme.Hom.id_appTop)
  · exact (Scheme.Hom.comp_appTop e.hom e.inv).symm.trans
      ((congrArg (fun q : literalOriginalAbsoluteNormalization K ⟶
        literalOriginalAbsoluteNormalization K => q.appTop)
        e.hom_inv_id).trans Scheme.Hom.id_appTop)

theorem originalNormalizationSourceGlobalRingIso_comm :
    (literalSexticOriginalToQuotient K).appTop ≫ (originalNormalizationSourceGlobalRingIso K).hom =
      (literalOriginalAbsoluteNormalizationToQ K).appTop := by
  let e := literalOriginalAbsoluteNormalizationIsoSource K
  let f := literalSexticOriginalToQuotient K
  let n := literalOriginalAbsoluteNormalizationToQ K
  change f.appTop ≫ e.hom.appTop = n.appTop
  exact (Scheme.Hom.comp_appTop e.hom f).symm.trans
    (congrArg (fun q : literalOriginalAbsoluteNormalization K ⟶ LiteralSexticQuotientProj K =>
      q.appTop) (literalOriginalAbsoluteNormalizationIsoSource_over K))

theorem originalNormalizationSourceGlobal_surjective_iff :
    Function.Surjective ((literalOriginalAbsoluteNormalizationToQ K).app
      (⊤ : (LiteralSexticQuotientProj K).Opens)) ↔
    Function.Surjective (literalSexticOriginalToQuotient K).appTop := by
  let e := originalNormalizationSourceGlobalRingIso K
  let f := (literalSexticOriginalToQuotient K).appTop
  let n := (literalOriginalAbsoluteNormalizationToQ K).appTop
  have h (a : Γ(LiteralSexticQuotientProj K, ⊤)) : e.hom (f a) = n a :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (originalNormalizationSourceGlobalRingIso_comm K)) a
  constructor
  · intro hn b
    obtain ⟨a, ha⟩ := hn (e.hom b)
    exact ⟨a, e.commRingCatIsoToRingEquiv.injective ((h a).trans ha)⟩
  · intro hf b
    obtain ⟨c, hc⟩ := e.commRingCatIsoToRingEquiv.surjective b
    obtain ⟨a, ha⟩ := hf c
    have ha' : f a = c := ha
    have hc' : e.hom c = b := hc
    exact ⟨a, (h a).symm.trans ((congrArg (fun v => e.hom v) ha').trans hc')⟩

end EPIPaperISexticProj
