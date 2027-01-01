import EPIPaperISexticOriginalQuotientGrading

/-! Register the canonical Tau quotient grading on the original named sextic quotient-piece
family. This changes neither the original ring, its plane weight, nor the graded quotient map. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

instance literalSexticQuotientGradedAlgebra :
    GradedAlgebra (literalSexticQuotientPiece K) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (planeGrade K)
    (literalSexticProjectiveIdeal K) (literalSexticProjectiveIdeal_homogeneous K)

end EPIPaperISexticProj
