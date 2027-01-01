import EPIPaperISexticOriginalAbsoluteNormalizationIsomorphism

/-! Define the actual pushforward-stalk map of the original canonical
normalization and its generic comparison on arbitrary affine opens. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev literalOriginalAbsNormalizationPushforward :=
  (TopCat.Presheaf.pushforward CommRingCat (literalOriginalAbsoluteNormalizationToQ K).base).obj
    (literalOriginalAbsoluteNormalization K).presheaf

/-- The stalk of the structure map into the direct image, over the target
point itself (not the stalk map to any selected source point). -/
def literalOriginalAbsNormalizationPushforwardStalkMap
    (x : LiteralSexticQuotientProj K) :
    (LiteralSexticQuotientProj K).presheaf.stalk x ⟶
      (literalOriginalAbsNormalizationPushforward K).stalk x :=
  (TopCat.Presheaf.stalkFunctor CommRingCat x).map
    (literalOriginalAbsoluteNormalizationToQ K).c

theorem literalOriginalAbsNormalizationPushforwardStalkMap_germ
    (U : (LiteralSexticQuotientProj K).Opens) (x : LiteralSexticQuotientProj K)
    (hx : x ∈ U) :
    (LiteralSexticQuotientProj K).presheaf.germ U x hx ≫
        literalOriginalAbsNormalizationPushforwardStalkMap K x =
      (literalOriginalAbsoluteNormalizationToQ K).app U ≫
        (literalOriginalAbsNormalizationPushforward K).germ U x hx :=
  TopCat.Presheaf.stalkFunctor_map_germ U x hx (literalOriginalAbsoluteNormalizationToQ K).c

private theorem literalOriginalAbsNormGenericLE (U : (LiteralSexticQuotientProj K).Opens) :
    let g := literalOriginalQGenericEmbedding K
    g ⁻¹ᵁ U ≤ g.toNormalization ⁻¹ᵁ (g.fromNormalization ⁻¹ᵁ U) := by
  let g := literalOriginalQGenericEmbedding K
  exact (show g ⁻¹ᵁ U = g.toNormalization ⁻¹ᵁ (g.fromNormalization ⁻¹ᵁ U) by
    rw [← Scheme.Hom.comp_preimage, g.toNormalization_fromNormalization]).le

/-- Pull the actual normalized sections into the sections of the genuine
generic function-field embedding on the same target open. -/
def literalOriginalAbsNormalizationAppToGeneric (U : (LiteralSexticQuotientProj K).Opens) :
    Γ(literalOriginalAbsoluteNormalization K, (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ U)
      ⟶ Γ(Spec (LiteralSexticQuotientProj K).functionField,
        (literalOriginalQGenericEmbedding K) ⁻¹ᵁ U) :=
  (literalOriginalQGenericEmbedding K).toNormalization.appLE _ _
    (literalOriginalAbsNormGenericLE K U)

private theorem commRingIso_comp_subalgebraVal_injective
    {A B C : CommRingCat.{u}} [Algebra A B]
    (S : Subalgebra A B) (e : C ≅ CommRingCat.of S) :
    Function.Injective
      (e.hom ≫ (CommRingCat.ofHom (Subalgebra.val S).toRingHom :
        CommRingCat.of S ⟶ B)) := by
  intro x y hxy
  have h' : e.hom x = e.hom y := by
    apply Subtype.ext
    exact hxy
  exact e.commRingCatIsoToRingEquiv.injective h'

theorem literalOriginalAbsNormalizationAppToGeneric_injective
    (U : (LiteralSexticQuotientProj K).Opens) (hU : IsAffineOpen U) :
    Function.Injective (literalOriginalAbsNormalizationAppToGeneric K U) := by
  let g := literalOriginalQGenericEmbedding K
  let A : CommRingCat := Γ(LiteralSexticQuotientProj K, U)
  let B : CommRingCat :=
    Γ(Spec (LiteralSexticQuotientProj K).functionField, g ⁻¹ᵁ U)
  let _ : Algebra A B := (g.app U).hom.toAlgebra
  have hInjective := commRingIso_comp_subalgebraVal_injective
    (A := A) (B := B) (integralClosure A B) (g.normalizationObjIso hU)
  have hEq := g.normalizationObjIso_hom_val hU
  change Function.Injective
    (g.toNormalization.appLE (g.fromNormalization ⁻¹ᵁ U) (g ⁻¹ᵁ U)
      (literalOriginalAbsNormGenericLE K U))
  exact (congrArg (fun f : Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) ⟶ B =>
    Function.Injective f) hEq).mp hInjective

end EPIPaperISexticProj
