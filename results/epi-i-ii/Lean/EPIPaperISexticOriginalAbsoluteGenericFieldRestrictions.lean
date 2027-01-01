import EPIPaperISexticOriginalAbsoluteNormalizationIsomorphism

/-! Identify the actual generic sections with the true function field on
arbitrary target neighborhoods of the generic point, not only the old three
fixed standard charts. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

/-- Restrict on the actual generic preimage, which is top, and identify its
sections with the function field of the original quotient. -/
def literalOriginalAbsGenericSectionsToField
    (U : (LiteralSexticQuotientProj K).Opens) (hU : genericPoint (LiteralSexticQuotientProj K) ∈ U) :
    Γ(Spec (LiteralSexticQuotientProj K).functionField,
      (literalOriginalQGenericEmbedding K) ⁻¹ᵁ U) ⟶
      (LiteralSexticQuotientProj K).functionField :=
  (Spec (LiteralSexticQuotientProj K).functionField).presheaf.map
      (homOfLE (literalOriginalQGenericEmbedding_preimage K U hU).ge).op ≫
    (Scheme.ΓSpecIso (LiteralSexticQuotientProj K).functionField).hom

theorem literalOriginalAbsGenericSectionsToField_restrict
    {U V : (LiteralSexticQuotientProj K).Opens} (hVU : V ≤ U)
    (hU : genericPoint (LiteralSexticQuotientProj K) ∈ U)
    (hV : genericPoint (LiteralSexticQuotientProj K) ∈ V) :
    (Spec (LiteralSexticQuotientProj K).functionField).presheaf.map
      (homOfLE ((literalOriginalQGenericEmbedding K).preimage_mono hVU)).op ≫
        literalOriginalAbsGenericSectionsToField K V hV =
      literalOriginalAbsGenericSectionsToField K U hU := by
  let X := LiteralSexticQuotientProj K
  let G := Spec X.functionField
  let g := literalOriginalQGenericEmbedding K
  let i : g ⁻¹ᵁ V ⟶ g ⁻¹ᵁ U := homOfLE (g.preimage_mono hVU)
  let j : (⊤ : G.Opens) ⟶ g ⁻¹ᵁ V :=
    homOfLE (literalOriginalQGenericEmbedding_preimage K V hV).ge
  let k : (⊤ : G.Opens) ⟶ g ⁻¹ᵁ U :=
    homOfLE (literalOriginalQGenericEmbedding_preimage K U hU).ge
  let e := Scheme.ΓSpecIso X.functionField
  have h : G.presheaf.map i.op ≫ G.presheaf.map j.op = G.presheaf.map k.op := by
    rw [← Functor.map_comp]
    exact congrArg G.presheaf.map (Subsingleton.elim _ _)
  change G.presheaf.map i.op ≫ G.presheaf.map j.op ≫ e.hom =
    G.presheaf.map k.op ≫ e.hom
  exact (Category.assoc (G.presheaf.map i.op) (G.presheaf.map j.op) e.hom).symm.trans
    (congrArg (fun m => m ≫ e.hom) h)

theorem literalOriginalAbsGenericSectionsToField_germ
    (U : (LiteralSexticQuotientProj K).Opens) (hU : genericPoint (LiteralSexticQuotientProj K) ∈ U) :
    (literalOriginalQGenericEmbedding K).app U ≫ literalOriginalAbsGenericSectionsToField K U hU =
      (LiteralSexticQuotientProj K).presheaf.germ U
        (genericPoint (LiteralSexticQuotientProj K)) hU := by
  let X := LiteralSexticQuotientProj K
  let G := Spec X.functionField
  let g := literalOriginalQGenericEmbedding K
  let e := Scheme.ΓSpecIso X.functionField
  let i : g ⁻¹ᵁ U ⟶ (⊤ : G.Opens) := homOfLE le_top
  let j : (⊤ : G.Opens) ⟶ g ⁻¹ᵁ U :=
    homOfLE (literalOriginalQGenericEmbedding_preimage K U hU).ge
  let a := X.presheaf.germ U (genericPoint X) hU
  have hApp : g.app U = a ≫ e.inv ≫ G.presheaf.map i.op := Scheme.fromSpecStalk_app hU
  have hInv : G.presheaf.map i.op ≫ G.presheaf.map j.op = 𝟙 Γ(G, ⊤) := by
    rw [← Functor.map_comp]
    exact (congrArg G.presheaf.map (Subsingleton.elim (i.op ≫ j.op) (𝟙 _))).trans
      (CategoryTheory.Functor.map_id G.presheaf _)
  change g.app U ≫ G.presheaf.map j.op ≫ e.hom = a
  calc
    _ = a ≫ e.inv ≫ ((G.presheaf.map i.op ≫ G.presheaf.map j.op) ≫ e.hom) := by
      rw [hApp]
      simp only [Category.assoc]
    _ = _ := by rw [hInv, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

end EPIPaperISexticProj
