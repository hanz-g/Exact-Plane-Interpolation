import TauCeti.AlgebraicGeometry.Scheme.Opens
import EPIPaperISexticOriginalNormalizationPrincipalPartsArrow

/-! Comparison of the actual normalization Gamma map with the genuine
source germ, on arbitrary original source opens. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K]
private abbrev Q := LiteralSexticQuotientProj K
private abbrev P := Proj (grade K)
private abbrev N := literalOriginalAbsoluteNormalization K
private abbrev n := literalOriginalAbsoluteNormalizationToQ K
private abbrev c := literalOriginalAbsoluteNormalizationToSource K

set_option backward.isDefEq.respectTransparency false in
private theorem originalGenericSourceOpen_toField (V : (P K).Opens)
    (hV : genericPoint (P K) ∈ V)
    (h : (⊤ : (Spec (Q K).functionField).Opens) ≤
      (literalOriginalGenericLiftToSource K) ⁻¹ᵁ V) :
    (literalOriginalGenericLiftToSource K).appLE V ⊤ h ≫
        (Scheme.ΓSpecIso (Q K).functionField).hom =
      (P K).presheaf.germ V (genericPoint (P K)) hV ≫ inv (literalOriginalGenericFieldArrow K) := by
  let G := Spec (Q K).functionField
  let S := Spec (P K).functionField
  let u := inv (literalOriginalGenericFieldArrow K)
  let v := (P K).fromSpecStalk (genericPoint (P K))
  let f := Spec.map u
  let a := (P K).presheaf.germ V (genericPoint (P K)) hV
  let eS := Scheme.ΓSpecIso (P K).functionField
  let eG := Scheme.ΓSpecIso (Q K).functionField
  let i : v ⁻¹ᵁ V ⟶ (⊤ : S.Opens) := homOfLE le_top
  let hf : (⊤ : G.Opens) ≤ f ⁻¹ᵁ (v ⁻¹ᵁ V) := h
  let j : (⊤ : G.Opens) ⟶ ⊤ := homOfLE le_top
  have hj : G.presheaf.map j.op = 𝟙 Γ(G, ⊤) :=
    (congrArg G.presheaf.map (Subsingleton.elim j.op (𝟙 _))).trans
      (CategoryTheory.Functor.map_id G.presheaf _)
  have hmap : S.presheaf.map i.op ≫ f.appLE (v ⁻¹ᵁ V) ⊤ hf = f.appTop := by
    have hm := Scheme.Hom.map_appLE f hf i.op
    change S.presheaf.map i.op ≫ f.appLE (v ⁻¹ᵁ V) ⊤ hf =
      f.appTop ≫ G.presheaf.map j.op at hm
    exact hm.trans ((congrArg (fun k => f.appTop ≫ k) hj).trans (Category.comp_id _))
  have hv : v.app V = a ≫ eS.inv ≫ S.presheaf.map i.op := Scheme.fromSpecStalk_app hV
  have hn : u ≫ eG.inv = eS.inv ≫ f.appTop := Scheme.ΓSpecIso_inv_naturality u
  change (f ≫ v).appLE V ⊤ h ≫ eG.hom = a ≫ u
  calc
    _ = (v.app V ≫ f.appLE (v ⁻¹ᵁ V) ⊤ hf) ≫ eG.hom :=
      congrArg (fun k => k ≫ eG.hom) (Scheme.Hom.comp_appLE f v V ⊤ hf)
    _ = a ≫ eS.inv ≫ ((S.presheaf.map i.op ≫ f.appLE (v ⁻¹ᵁ V) ⊤ hf) ≫ eG.hom) := by
      rw [hv]
      simp only [Category.assoc]
    _ = a ≫ (eS.inv ≫ f.appTop) ≫ eG.hom := by
      rw [hmap]
      simp only [Category.assoc]
    _ = a ≫ u := by
      rw [← hn]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalization_gamma_of_original_source_section
    (U : (Q K).Opens) (hU : genericPoint (Q K) ∈ U)
    (V : (P K).Opens) (hV : genericPoint (P K) ∈ V)
    (hUV : n K ⁻¹ᵁ U ≤ c K ⁻¹ᵁ V) :
    (c K).app V ≫ (N K).presheaf.map (homOfLE hUV).op ≫
        literalOriginalAbsNormalizationToFunctionField K U hU =
      (P K).presheaf.germ V (genericPoint (P K)) hV ≫ inv (literalOriginalGenericFieldArrow K) := by
  let g := literalOriginalQGenericEmbedding K
  let t := g.toNormalization
  let G := Spec (Q K).functionField
  let A := g ⁻¹ᵁ U
  let B := n K ⁻¹ᵁ U
  let e := Scheme.ΓSpecIso (Q K).functionField
  let hA : A ≤ t ⁻¹ᵁ B :=
    ((congrArg (fun f : G ⟶ Q K => f ⁻¹ᵁ U) g.toNormalization_fromNormalization).symm.trans
      (Scheme.Hom.comp_preimage t (n K) U)).le
  let j : (⊤ : G.Opens) ⟶ A := homOfLE (literalOriginalQGenericEmbedding_preimage K U hU).ge
  let hB : (⊤ : G.Opens) ≤ t ⁻¹ᵁ B := j.le.trans hA
  let hC : (⊤ : G.Opens) ≤ (t ≫ c K) ⁻¹ᵁ V :=
    (hB.trans (t.preimage_mono hUV)).trans (Scheme.Hom.comp_preimage t (c K) V).ge
  let he := literalOriginalAbsoluteNormalizationToSource_onGeneric K
  let hD : (⊤ : G.Opens) ≤ (literalOriginalGenericLiftToSource K) ⁻¹ᵁ V :=
    hC.trans (congrArg (fun f : G ⟶ P K => f ⁻¹ᵁ V) he).le
  have hγ : literalOriginalAbsNormalizationToFunctionField K U hU = t.appLE B ⊤ hB ≫ e.hom := by
    change t.appLE B A hA ≫ G.presheaf.map j.op ≫ e.hom = _
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun k => k ≫ e.hom) (Scheme.Hom.appLE_map t hA j.op))
  calc
    _ = ((c K).appLE V B hUV ≫ t.appLE B ⊤ hB) ≫ e.hom := by
      rw [hγ]
      unfold Scheme.Hom.appLE
      simp only [Category.assoc]
    _ = (t ≫ c K).appLE V ⊤ hC ≫ e.hom :=
      congrArg (fun k => k ≫ e.hom) (Scheme.Hom.appLE_comp_appLE t (c K) V B ⊤ hUV hB)
    _ = (literalOriginalGenericLiftToSource K).appLE V ⊤ hD ≫ e.hom :=
      congrArg (fun k => k ≫ e.hom) (Scheme.Hom.congr_appLE _ he V ⊤ hC hD)
    _ = _ := originalGenericSourceOpen_toField K V hV hD

end EPIPaperISexticProj
