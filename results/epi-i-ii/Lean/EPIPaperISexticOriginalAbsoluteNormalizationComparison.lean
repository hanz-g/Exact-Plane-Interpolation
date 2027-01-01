import EPIPaperISexticOriginalAbsoluteGenericPoint
import EPIPaperISexticOriginalGlobalFinite
import Mathlib.AlgebraicGeometry.Normalization

/-! The absolute normalization candidate of the original integral Q,
defined by relative normalization of Spec(its own function field)→Q.
We construct the canonical comparison to the original source. Its
isomorphism criterion is a further affine integral-closure proof. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

def literalOriginalAbsoluteNormalization : Scheme.{u} :=
  (literalOriginalQGenericEmbedding K).normalization

def literalOriginalAbsoluteNormalizationToQ :
    literalOriginalAbsoluteNormalization K ⟶ LiteralSexticQuotientProj K :=
  (literalOriginalQGenericEmbedding K).fromNormalization

def literalOriginalAbsoluteNormalizationToSource [CharZero K] :
    literalOriginalAbsoluteNormalization K ⟶ Proj (grade K) := by
  let _ : IsFinite (literalSexticOriginalToQuotient K) :=
    literalSexticOriginalToQuotient_isFinite K
  exact (literalOriginalQGenericEmbedding K).normalizationDesc
    (literalOriginalGenericLiftToSource K) (literalSexticOriginalToQuotient K)
    (literalOriginalQGenericEmbedding_factors K)

theorem literalOriginalAbsoluteNormalizationToSource_over [CharZero K] :
    literalOriginalAbsoluteNormalizationToSource K ≫ literalSexticOriginalToQuotient K =
      literalOriginalAbsoluteNormalizationToQ K := by
  let _ : IsFinite (literalSexticOriginalToQuotient K) :=
    literalSexticOriginalToQuotient_isFinite K
  exact (literalOriginalQGenericEmbedding K).normalizationDesc_comp
    (literalOriginalGenericLiftToSource K) (literalSexticOriginalToQuotient K)
    (literalOriginalQGenericEmbedding_factors K)

theorem literalOriginalAbsoluteNormalizationToSource_onGeneric [CharZero K] :
    (literalOriginalQGenericEmbedding K).toNormalization ≫
      literalOriginalAbsoluteNormalizationToSource K = literalOriginalGenericLiftToSource K := by
  let _ : IsFinite (literalSexticOriginalToQuotient K) :=
    literalSexticOriginalToQuotient_isFinite K
  exact (literalOriginalQGenericEmbedding K).toNormalization_normalizationDesc
    (literalOriginalGenericLiftToSource K) (literalSexticOriginalToQuotient K)
    (literalOriginalQGenericEmbedding_factors K)

end EPIPaperISexticProj
