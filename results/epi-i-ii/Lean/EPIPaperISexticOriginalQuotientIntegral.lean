import BiranIINonemptyIntegralProj
import EPIPaperISexticOriginalY0MarkedStalkTransport

/-! The same original Proj of the graded prime substitution quotient is
nonempty and integral. The only witness is its verified Y₀ open immersion. -/
open AlgebraicGeometry
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem originalSexticQuotientProj_nonempty : Nonempty (LiteralSexticQuotientProj K) :=
  Nonempty.map (originalY0SpecInclusion K) inferInstance

instance originalSexticQuotientProj_isIntegral : IsIntegral (LiteralSexticQuotientProj K) := by
  let : Nonempty (LiteralSexticQuotientProj K) := originalSexticQuotientProj_nonempty K
  let : IsDomain (SexticLiteralQuot K) := inferInstance
  exact BiranII.nonempty_integral_proj (literalSexticQuotientPiece K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
