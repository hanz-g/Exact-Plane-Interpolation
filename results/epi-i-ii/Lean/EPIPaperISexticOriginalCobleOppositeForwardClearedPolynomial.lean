import EPIPaperISexticOriginalCobleOppositeForwardClearedSignedPolynomial

/-! Clear the exact determinant power in (13.5) in the true polynomial
ring. This uses equality of the two original binary forms over K(z),
not an independently postulated equality after passing to a branch. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev H (F : WChartRing K) (h q : ℕ) := originalCobleWPolynomialBinaryForm K F h q

theorem original_Coble_opposite_forward_cleared_polynomial
    (F G : WChartRing K) (h q p u : ℕ)
    (hTransform : originalCobleOppositeFractionTransform K h (u : ℤ) (H K G h p) = H K F h q) :
    Polynomial.C ((originalCobleOppositeP2 K)^u)*originalCobleWTransposedPolynomial K F h q =
      originalCobleOppositeForwardNumerator K G h p := by
  simpa using original_Coble_opposite_forward_cleared_polynomial_signed
    K F G h q p u hTransform

end EPIPaperISexticProj.E0AlgebraicSpecialization
