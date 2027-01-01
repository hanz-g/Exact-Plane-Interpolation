import EPIPaperISexticOriginalAbsoluteStandardIntegralClosure
import EPIPaperISexticOriginalAbsoluteNormalizationComparison

/-! Chart identification on the actual absolute normalization of the
original Q. The base field sections are identified by the genuine generic
arrow. The remaining assertion is that the global comparison restricts
to these isomorphisms; that is not assumed here. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] (i : Fin 3)

private abbrev OriginalGenericSpec := Spec (literalOriginalAbsField K)
private abbrev OriginalGenericChartOpen :=
  literalOriginalQGenericEmbedding K ⁻¹ᵁ literalOriginalAbsStdOpen K i
private abbrev OriginalGenericChartSections := Γ(OriginalGenericSpec K, OriginalGenericChartOpen K i)

def literalOriginalAbsStdGenericSectionsIso :
    OriginalGenericChartSections K i ≅ literalOriginalAbsField K := by
  let G := OriginalGenericSpec K
  let W := OriginalGenericChartOpen K i
  have hW : W = ⊤ :=
    literalOriginalQGenericEmbedding_preimage K (literalOriginalAbsStdOpen K i)
      (literalOriginalAbsStdOpen_hasGeneric K i)
  let e : Γ(G, W) ≅ Γ(G, ⊤) := G.presheaf.mapIso (eqToIso hW.symm).op
  exact e ≪≫ Scheme.ΓSpecIso (literalOriginalAbsField K)

theorem literalOriginalAbsStdGenericSectionsIso_germ :
    (literalOriginalQGenericEmbedding K).app (literalOriginalAbsStdOpen K i) ≫
      (literalOriginalAbsStdGenericSectionsIso K i).hom =
    (LiteralSexticQuotientProj K).germToFunctionField (literalOriginalAbsStdOpen K i) := by
  let Q := LiteralSexticQuotientProj K
  let G := OriginalGenericSpec K
  let W := OriginalGenericChartOpen K i
  let U := literalOriginalAbsStdOpen K i
  let L := literalOriginalAbsField K
  let g := literalOriginalQGenericEmbedding K
  let hU : genericPoint Q ∈ U := literalOriginalAbsStdOpen_hasGeneric K i
  let hW : W = ⊤ := literalOriginalQGenericEmbedding_preimage K U hU
  let e : Γ(G, W) ≅ Γ(G, ⊤) := G.presheaf.mapIso (eqToIso hW.symm).op
  let r := Scheme.ΓSpecIso L
  let a := Q.germToFunctionField U
  have hr : G.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op = e.inv := by
    change G.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op =
      G.presheaf.map ((eqToIso hW.symm).inv).op
    exact congrArg (fun k : W ⟶ (⊤ : G.Opens) => G.presheaf.map k.op)
      (Subsingleton.elim _ _)
  have happ : g.app U = a ≫ r.inv ≫ G.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op :=
    Scheme.fromSpecStalk_app hU
  change g.app U ≫ (e ≪≫ r).hom = a
  rw [happ, hr]
  simp [Category.assoc]

private abbrev OriginalNormalizedChartOpen :=
  literalOriginalAbsoluteNormalizationToQ K ⁻¹ᵁ literalOriginalAbsStdOpen K i

def literalOriginalAbsoluteNormalizationStdSectionsIso [CharZero K] :
    Γ(literalOriginalAbsoluteNormalization K, OriginalNormalizedChartOpen K i) ≅
      literalOriginalAbsStdB K i := by
  let A := literalOriginalAbsStdA K i
  let C := OriginalGenericChartSections K i
  let L := literalOriginalAbsField K
  let U := literalOriginalAbsStdOpen K i
  let Q := LiteralSexticQuotientProj K
  let g := literalOriginalQGenericEmbedding K
  let _ : Algebra A C := (g.app U).hom.toAlgebra
  let _ : Algebra A (literalOriginalAbsStdB K i) := (literalOriginalAbsStdMap K i).hom.toAlgebra
  let _ : Algebra A L := (Q.germToFunctionField U).hom.toAlgebra
  let e := literalOriginalAbsStdGenericSectionsIso K i
  let eA : C ≃ₐ[A] L := AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv <| by
    intro a
    exact congrArg (fun q : A ⟶ L => q a) (literalOriginalAbsStdGenericSectionsIso_germ K i)
  let e₀ : Γ(literalOriginalAbsoluteNormalization K, OriginalNormalizedChartOpen K i) ≅
      CommRingCat.of (integralClosure A C) :=
    g.normalizationObjIso (literalOriginalAbsStdOpen_isAffine K i)
  exact e₀ ≪≫ eA.mapIntegralClosure.toRingEquiv.toCommRingCatIso ≪≫
    (literalOriginalAbsStdIntegralClosureIso K i).symm.toRingEquiv.toCommRingCatIso

def literalOriginalAbsoluteNormalizationStdSchemeIso [CharZero K] :
    (OriginalNormalizedChartOpen K i).toScheme ≅ (literalOriginalAbsStdSourceOpen K i).toScheme := by
  let _ : IsIntegralHom (literalOriginalAbsoluteNormalizationToQ K) :=
    inferInstanceAs (IsIntegralHom (literalOriginalQGenericEmbedding K).fromNormalization)
  have hN : IsAffineOpen (OriginalNormalizedChartOpen K i) :=
    (literalOriginalAbsStdOpen_isAffine K i).preimage (literalOriginalAbsoluteNormalizationToQ K)
  exact hN.isoSpec ≪≫
    Scheme.Spec.mapIso (literalOriginalAbsoluteNormalizationStdSectionsIso K i).symm.op ≪≫
    (literalOriginalAbsStdSourceOpen_isAffine K i).isoSpec.symm

end EPIPaperISexticProj
