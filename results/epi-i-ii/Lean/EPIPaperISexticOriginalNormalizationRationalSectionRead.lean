import EPIPaperISexticOriginalNormalizationPrincipalPartsArrow

/-! Explicit natural readback into the original function field from its
generic rational sheaf, at genuinely nonempty opens of the original Q. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev Q := LiteralSexticQuotientProj K
private abbrev R := originalCurveRationalSheaf K
private abbrev F := AddCommGrpCat.of (Q K).functionField
private abbrev η := genericPoint (Q K)

abbrev originalCurveRationalSectionRead (U : (Q K).Opens) (hU : η K ∈ U) :
    (R K).obj.obj (op U) ≅ F K :=
  eqToIso (originalCurveRationalSheaf_obj_of_generic_mem K U hU)

set_option backward.isDefEq.respectTransparency false in
theorem originalCurveRationalSectionRead_restrict
    {U V : (Q K).Opens} (i : V ⟶ U) (hU : η K ∈ U) (hV : η K ∈ V) :
    (R K).obj.map i.op ≫ (originalCurveRationalSectionRead K V hV).hom =
      (originalCurveRationalSectionRead K U hU).hom := by
  classical
  change (skyscraperPresheaf (η K) (F K)).map i.op ≫
      eqToHom (originalCurveRationalSheaf_obj_of_generic_mem K V hV) =
    eqToHom (originalCurveRationalSheaf_obj_of_generic_mem K U hU)
  rw [skyscraperPresheaf_map, dite_eq_left (show η K ∈ (op V).unop from hV)]
  exact eqToHom_trans _ _

end EPIPaperISexticProj
