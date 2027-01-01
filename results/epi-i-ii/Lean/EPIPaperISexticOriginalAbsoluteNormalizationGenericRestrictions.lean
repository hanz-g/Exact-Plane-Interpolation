import TauCeti.AlgebraicGeometry.Scheme.Opens
import EPIPaperISexticOriginalAbsoluteGenericFieldRestrictions
import EPIPaperISexticOriginalAbsoluteNormalizationPushforwardStalk

/-! The actual normalization's section map into the true function field
respects restriction and extends the original scheme germ. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

def literalOriginalAbsNormalizationToFunctionField
    (U : (LiteralSexticQuotientProj K).Opens) (hU : genericPoint (LiteralSexticQuotientProj K) ∈ U) :=
  literalOriginalAbsNormalizationAppToGeneric K U ≫ literalOriginalAbsGenericSectionsToField K U hU

private theorem literalOriginalAbsNormalizationAppToGeneric_restrict
    {U V : (LiteralSexticQuotientProj K).Opens} (hVU : V ≤ U) :
    (literalOriginalAbsoluteNormalization K).presheaf.map
        (homOfLE ((literalOriginalAbsoluteNormalizationToQ K).preimage_mono hVU)).op ≫
      literalOriginalAbsNormalizationAppToGeneric K V =
      literalOriginalAbsNormalizationAppToGeneric K U ≫
        (Spec (LiteralSexticQuotientProj K).functionField).presheaf.map
          (homOfLE ((literalOriginalQGenericEmbedding K).preimage_mono hVU)).op := by
  let g := literalOriginalQGenericEmbedding K
  let n := g.fromNormalization
  let t := g.toNormalization
  let m : n ⁻¹ᵁ V ⟶ n ⁻¹ᵁ U := homOfLE (n.preimage_mono hVU)
  let j : g ⁻¹ᵁ V ⟶ g ⁻¹ᵁ U := homOfLE (g.preimage_mono hVU)
  let h (W : (LiteralSexticQuotientProj K).Opens) :
      g ⁻¹ᵁ W ≤ t ⁻¹ᵁ (n ⁻¹ᵁ W) := by
    change g ⁻¹ᵁ W ≤ g.toNormalization ⁻¹ᵁ (g.fromNormalization ⁻¹ᵁ W)
    exact (show g ⁻¹ᵁ W = g.toNormalization ⁻¹ᵁ (g.fromNormalization ⁻¹ᵁ W) by
      rw [← Scheme.Hom.comp_preimage, g.toNormalization_fromNormalization]).le
  change g.normalization.presheaf.map m.op ≫ t.appLE (n ⁻¹ᵁ V) (g ⁻¹ᵁ V) (h V) =
    t.appLE (n ⁻¹ᵁ U) (g ⁻¹ᵁ U) (h U) ≫
      (Spec (LiteralSexticQuotientProj K).functionField).presheaf.map j.op
  exact (Scheme.Hom.map_appLE t (h V) m.op).trans (Scheme.Hom.appLE_map t (h U) j.op).symm

theorem literalOriginalAbsNormalizationToFunctionField_restrict
    {U V : (LiteralSexticQuotientProj K).Opens} (hVU : V ≤ U)
    (hU : genericPoint (LiteralSexticQuotientProj K) ∈ U)
    (hV : genericPoint (LiteralSexticQuotientProj K) ∈ V) :
    (literalOriginalAbsoluteNormalization K).presheaf.map
        (homOfLE ((literalOriginalAbsoluteNormalizationToQ K).preimage_mono hVU)).op ≫
      literalOriginalAbsNormalizationToFunctionField K V hV =
      literalOriginalAbsNormalizationToFunctionField K U hU := by
  unfold literalOriginalAbsNormalizationToFunctionField
  rw [← Category.assoc, literalOriginalAbsNormalizationAppToGeneric_restrict K hVU,
    Category.assoc, literalOriginalAbsGenericSectionsToField_restrict K hVU hU hV]

theorem literalOriginalAbsNormalizationToFunctionField_germ
    (U : (LiteralSexticQuotientProj K).Opens)
    (hU : genericPoint (LiteralSexticQuotientProj K) ∈ U) :
    (literalOriginalAbsoluteNormalizationToQ K).app U ≫
        literalOriginalAbsNormalizationToFunctionField K U hU =
      (LiteralSexticQuotientProj K).presheaf.germ U
        (genericPoint (LiteralSexticQuotientProj K)) hU := by
  let g := literalOriginalQGenericEmbedding K
  let n := g.fromNormalization
  let t := g.toNormalization
  let W := g ⁻¹ᵁ U
  let r := literalOriginalAbsGenericSectionsToField K U hU
  let e : t ≫ n = g := g.toNormalization_fromNormalization
  let he : W ≤ (t ≫ n) ⁻¹ᵁ U := (congrArg (fun h => h ⁻¹ᵁ U) e).ge
  have hc : n.app U ≫ literalOriginalAbsNormalizationAppToGeneric K U =
      (t ≫ n).appLE U W he := (Scheme.Hom.comp_appLE t n U W he).symm
  change n.app U ≫ literalOriginalAbsNormalizationAppToGeneric K U ≫ r = _
  calc
    _ = (n.app U ≫ literalOriginalAbsNormalizationAppToGeneric K U) ≫ r :=
      (Category.assoc _ _ _).symm
    _ = g.app U ≫ r := congrArg (fun f => f ≫ r)
      (hc.trans ((Scheme.Hom.congr_appLE _ e U W he le_rfl).trans (Scheme.Hom.appLE_eq_app g)))
    _ = _ := literalOriginalAbsGenericSectionsToField_germ K U hU

private theorem isIntegral_isoIntegralClosure_comp
    {A B C F : CommRingCat.{u}} [Algebra A B] [Algebra A F]
    (e : C ≅ CommRingCat.of (integralClosure A B))
    (p : C ⟶ B) (c : B ⟶ F)
    (h : e.hom ≫ (CommRingCat.ofHom (integralClosure A B).val.toRingHom :
      CommRingCat.of (integralClosure A B) ⟶ B) = p)
    (hscalar : algebraMap A F = c.hom.comp (algebraMap A B))
    (b : C) : IsIntegral A ((p ≫ c) b) := by
  let z : integralClosure A B := e.hom b
  let φ : B →ₐ[A] F :=
    { toRingHom := c.hom
      commutes' := fun x => (DFunLike.congr_fun hscalar x).symm }
  have hVal : (z : B) = p b :=
    DFunLike.congr_fun (congrArg (fun f : C ⟶ B => f.hom) h) b
  have hZ : IsIntegral A (z : B) := z.property
  have hInt : IsIntegral A (φ (z : B)) := hZ.map φ
  have hRead : φ (z : B) = (p ≫ c) b := congrArg (fun x : B => c x) hVal
  exact (congrArg (fun x : F => IsIntegral A x) hRead).mp hInt

theorem literalOriginalAbsNormalizationToFunctionField_integral
    (U : (LiteralSexticQuotientProj K).Opens) (hAff : IsAffineOpen U)
    (hU : genericPoint (LiteralSexticQuotientProj K) ∈ U)
    (b : Γ(literalOriginalAbsoluteNormalization K, (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ U)) :
    let X := LiteralSexticQuotientProj K
    letI := (X.presheaf.germ U (genericPoint X) hU).hom.toAlgebra
    IsIntegral Γ(X, U) (literalOriginalAbsNormalizationToFunctionField K U hU b) := by
  let X := LiteralSexticQuotientProj K
  let g := literalOriginalQGenericEmbedding K
  let A : CommRingCat := Γ(X, U)
  let B : CommRingCat := Γ(Spec X.functionField, g ⁻¹ᵁ U)
  let F : CommRingCat := X.functionField
  let _ : Algebra A B := (g.app U).hom.toAlgebra
  let _ : Algebra A F := (X.presheaf.germ U (genericPoint X) hU).hom.toAlgebra
  let c : B ⟶ F := literalOriginalAbsGenericSectionsToField K U hU
  have hScalar : algebraMap A F = c.hom.comp (algebraMap A B) := by
    change (X.presheaf.germ U (genericPoint X) hU).hom = c.hom.comp (g.app U).hom
    exact (congrArg (fun f : A ⟶ F => f.hom)
      (literalOriginalAbsGenericSectionsToField_germ K U hU)).symm
  change IsIntegral A ((literalOriginalAbsNormalizationAppToGeneric K U ≫ c) b)
  exact isIntegral_isoIntegralClosure_comp (A := A) (B := B) (F := F)
    (g.normalizationObjIso hAff) (literalOriginalAbsNormalizationAppToGeneric K U) c
    (g.normalizationObjIso_hom_val hAff) hScalar b

end EPIPaperISexticProj
