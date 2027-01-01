import EPIPaperISexticOriginalCobleNormalizationGluedIsoNamedLiteral

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleStrictTransformIsoSource :
    OriginalCobleActualStrictTransform K ≅ Proj (grade K) :=
  let e : literalOriginalAbsoluteNormalization K ≅ OriginalCobleActualStrictTransform K :=
    originalCobleNormalizationIsoStrictTransform K
  let p : literalOriginalAbsoluteNormalization K ≅ Proj (grade K) :=
    literalOriginalAbsoluteNormalizationIsoSource K
  e.symm ≪≫ p

theorem originalCobleStrictTransformIsoSource_over_curve :
    (originalCobleStrictTransformIsoSource K).hom ≫ literalSexticOriginalToQuotient K =
      originalCobleActualStrictTransformToCurve K := by
  let T := OriginalCobleActualStrictTransform K
  let Q := LiteralSexticQuotientProj K
  let N := literalOriginalAbsoluteNormalization K
  let S := Proj (grade K)
  let e : N ≅ T := originalCobleNormalizationIsoStrictTransform K
  let s : N ≅ S := literalOriginalAbsoluteNormalizationIsoSource K
  let p : S ⟶ Q := literalSexticOriginalToQuotient K
  let h : T ⟶ Q := originalCobleActualStrictTransformToCurve K
  let n : N ⟶ Q := literalOriginalAbsoluteNormalizationToQ K
  have readHom : (originalCobleStrictTransformIsoSource K).hom = e.inv ≫ s.hom := rfl
  have hs : s.hom ≫ p = n := literalOriginalAbsoluteNormalizationIsoSource_over K
  have he : e.inv ≫ n = h :=
    literalOriginalCobleNormalizationIsoStrictTransform_inv_over_curve K
  exact (congrArg (fun f : T ⟶ S => f ≫ p) readHom).trans
    ((Category.assoc e.inv s.hom p).trans
      ((congrArg (fun f : N ⟶ Q => e.inv ≫ f) hs).trans he))

end EPIPaperISexticProj.E0AlgebraicSpecialization
