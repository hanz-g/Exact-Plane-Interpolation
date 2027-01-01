import EPIPaperISexticOriginalAbsoluteNormalizationGenericRestrictions
import EPIPaperISexticOriginalAxisIntegralClosureStalk

/-! For a true normalization section on an affine neighborhood of an
original axis point, the generic value is integral in the actual local ring
and is represented by a section on a smaller actual affine neighborhood. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] (axis : Bool)

private abbrev originalNormalizationAxisPoint :=
  originalQAxisParameterPoint K (literalOriginalAxisDen axis)
    (literalOriginalAxisDen_ne_zero axis)

/-- Move integrality from the actual affine sections to the original axis
stalk using the same generic-germ action on the fixed function field. -/
theorem originalAbsoluteNormalization_axisSection_integralOverStalk
    (K : Type u) [Field K] [CharZero K] (axis : Bool)
    (U : (LiteralSexticQuotientProj K).Opens) (hAff : IsAffineOpen U)
    (hAxis : originalNormalizationAxisPoint K axis ∈ U)
    (hη : genericPoint (LiteralSexticQuotientProj K) ∈ U)
    (b : Γ(literalOriginalAbsoluteNormalization K, (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ U)) :
    IsIntegral ((LiteralSexticQuotientProj K).presheaf.stalk
      (originalNormalizationAxisPoint K axis))
      (literalOriginalAbsNormalizationToFunctionField K U hη b) := by
  let X := LiteralSexticQuotientProj K
  let x := originalNormalizationAxisPoint K axis
  let A := Γ(X, U)
  let S := X.presheaf.stalk x
  let F := X.functionField
  let _ : Nonempty U := ⟨⟨x, hAxis⟩⟩
  let _ : Algebra A F := (X.presheaf.germ U (genericPoint X) hη).hom.toAlgebra
  let g : A →+* S := (X.presheaf.germ U x hAxis).hom
  have hg : (algebraMap S F).comp g = (RingHom.id F).comp (algebraMap A F) := by
    apply RingHom.ext
    intro a
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hAxis a
  have hi : IsIntegral A (literalOriginalAbsNormalizationToFunctionField K U hη b) :=
    literalOriginalAbsNormalizationToFunctionField_integral K U hAff hη b
  exact IsIntegral.map_of_comp_eq g (RingHom.id F) hg hi

/-- The same generic value has a representative on an actual smaller affine
open through the original axis point, with both containments retained. -/
theorem originalAbsoluteNormalization_axisSection_exists_affineGerm
    (U : (LiteralSexticQuotientProj K).Opens) (hAff : IsAffineOpen U)
    (hAxis : originalNormalizationAxisPoint K axis ∈ U)
    (hη : genericPoint (LiteralSexticQuotientProj K) ∈ U)
    (b : Γ(literalOriginalAbsoluteNormalization K, (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ U)) :
    ∃ (W : (LiteralSexticQuotientProj K).Opens)
      (_ : IsAffineOpen W) (_ : originalNormalizationAxisPoint K axis ∈ W)
      (_ : W ≤ U) (hηW : genericPoint (LiteralSexticQuotientProj K) ∈ W)
      (a : Γ(LiteralSexticQuotientProj K, W)),
      (LiteralSexticQuotientProj K).presheaf.germ W
        (genericPoint (LiteralSexticQuotientProj K)) hηW a =
        literalOriginalAbsNormalizationToFunctionField K U hη b := by
  let X := LiteralSexticQuotientProj K
  let x := originalNormalizationAxisPoint K axis
  let S := X.presheaf.stalk x
  let F := X.functionField
  let val := literalOriginalAbsNormalizationToFunctionField K U hη b
  let _ : IsIntegrallyClosed S := originalQAxisParameterPoint_stalk_integrallyClosed K axis
  have hi : IsIntegral S val :=
    originalAbsoluteNormalization_axisSection_integralOverStalk K axis U hAff hAxis hη b
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  obtain ⟨V, hxV, _, s, hVs⟩ :=
    TopCat.Presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens X.presheaf x a
  have hxUV : x ∈ U ⊓ V := ⟨hAxis, hxV⟩
  obtain ⟨W, hAffW, hxW, hW⟩ := exists_isAffineOpen_mem_and_subset hxUV
  have hWUV : W ≤ U ⊓ V := hW
  have hWU : W ≤ U := hWUV.trans inf_le_left
  have hWV : W ≤ V := hWUV.trans inf_le_right
  have hηW : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨x, ⟨Set.mem_univ x, hxW⟩⟩
  let _ : Nonempty W := ⟨⟨x, hxW⟩⟩
  let r : Γ(X, W) := X.presheaf.map (homOfLE hWV).op s
  have hr : X.presheaf.germ W x hxW r = a :=
    (X.presheaf.germ_res_apply (homOfLE hWV) x hxW s).trans hVs
  have hg : algebraMap S F (X.presheaf.germ W x hxW r) =
      X.presheaf.germ W (genericPoint X) hηW r :=
    Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hxW r
  exact ⟨W, hAffW, hxW, hWU, hηW, r,
    hg.symm.trans ((congrArg (algebraMap S F) hr).trans ha)⟩

end EPIPaperISexticProj
