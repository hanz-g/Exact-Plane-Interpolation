import EPIPaperISexticOriginalAbsoluteNormalizationGenericRestrictions
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

/-- Move integrality from the actual affine sections to the original point
stalk using the same generic-germ action on the fixed function field. -/
private theorem originalAbsoluteNormalization_normalPointSection_integralOverStalk
    (x : LiteralSexticQuotientProj K)
    (U : (LiteralSexticQuotientProj K).Opens) (hAff : IsAffineOpen U)
    (hAxis : x ∈ U)
    (hη : genericPoint (LiteralSexticQuotientProj K) ∈ U)
    (b : Γ(literalOriginalAbsoluteNormalization K, (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ U)) :
    IsIntegral ((LiteralSexticQuotientProj K).presheaf.stalk x)
      (literalOriginalAbsNormalizationToFunctionField K U hη b) := by
  let X := LiteralSexticQuotientProj K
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
open through the given original Q point, with both containments retained. -/
theorem originalAbsoluteNormalization_normalPointSection_exists_affineGerm
    (x : LiteralSexticQuotientProj K)
    (hNormal : IsIntegrallyClosed ((LiteralSexticQuotientProj K).presheaf.stalk x))
    (U : (LiteralSexticQuotientProj K).Opens) (hAff : IsAffineOpen U)
    (hAxis : x ∈ U)
    (hη : genericPoint (LiteralSexticQuotientProj K) ∈ U)
    (b : Γ(literalOriginalAbsoluteNormalization K, (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ U)) :
    ∃ (W : (LiteralSexticQuotientProj K).Opens)
      (_ : IsAffineOpen W) (_ : x ∈ W)
      (_ : W ≤ U) (hηW : genericPoint (LiteralSexticQuotientProj K) ∈ W)
      (a : Γ(LiteralSexticQuotientProj K, W)),
      (LiteralSexticQuotientProj K).presheaf.germ W
        (genericPoint (LiteralSexticQuotientProj K)) hηW a =
        literalOriginalAbsNormalizationToFunctionField K U hη b := by
  let X := LiteralSexticQuotientProj K
  let S := X.presheaf.stalk x
  let F := X.functionField
  let val := literalOriginalAbsNormalizationToFunctionField K U hη b
  let _ : IsIntegrallyClosed S := hNormal
  have hi : IsIntegral S val :=
    originalAbsoluteNormalization_normalPointSection_integralOverStalk K x U hAff hAxis hη b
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
