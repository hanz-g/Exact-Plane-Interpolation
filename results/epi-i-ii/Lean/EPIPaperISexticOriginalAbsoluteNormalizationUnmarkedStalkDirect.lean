import EPIPaperISexticOriginalAbsoluteNormalizationNormalPointPushforward
import EPIPaperISexticOriginalQUnmarkedStalkNormal

/-! Consume the already verified pure local normality on the original
unmarked set. No separate axis-affine-germ implementation is needed. -/
noncomputable section
namespace EPIPaperISexticProj
open AlgebraicGeometry
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalAbsoluteNormalization_unmarkedStalkMap_bijective
    (x : LiteralSexticQuotientProj K) (hx : x ∉ Set.range (originalY0MarkedPoint K)) :
    Function.Bijective (literalOriginalAbsNormalizationPushforwardStalkMap K x).hom :=
  originalAbsoluteNormalization_normalPointPushforwardStalkMap_bijective K x
    (originalQ_stalk_isIntegrallyClosed_off_marks K x hx)

end EPIPaperISexticProj
