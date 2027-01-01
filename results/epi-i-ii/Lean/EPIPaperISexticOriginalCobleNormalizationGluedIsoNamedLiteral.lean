import EPIPaperISexticOriginalCobleNormalizationGluedIso

noncomputable section
open AlgebraicGeometry CategoryTheory
open EPIPaperISexticProj EPIPaperISexticProj.E0AlgebraicSpecialization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem literalOriginalCobleNormalizationIsoStrictTransform_over_curve :
    (originalCobleNormalizationIsoStrictTransform K).hom ≫
      originalCobleActualStrictTransformToCurve K =
      literalOriginalAbsoluteNormalizationToQ K :=
  originalCobleNormalizationIsoStrictTransform_over_curve K

theorem literalOriginalCobleNormalizationIsoStrictTransform_inv_over_curve :
    (originalCobleNormalizationIsoStrictTransform K).inv ≫
      literalOriginalAbsoluteNormalizationToQ K =
      originalCobleActualStrictTransformToCurve K := by
  let e := originalCobleNormalizationIsoStrictTransform K
  let h := originalCobleActualStrictTransformToCurve K
  let n := literalOriginalAbsoluteNormalizationToQ K
  have w : e.hom ≫ h = n := originalCobleNormalizationIsoStrictTransform_over_curve K
  have c : e.inv ≫ n = e.inv ≫ (e.hom ≫ h) :=
    congrArg (fun f : literalOriginalAbsoluteNormalization K ⟶ LiteralSexticQuotientProj K =>
      e.inv ≫ f) w.symm
  exact c.trans (e.inv_hom_id_assoc h)
