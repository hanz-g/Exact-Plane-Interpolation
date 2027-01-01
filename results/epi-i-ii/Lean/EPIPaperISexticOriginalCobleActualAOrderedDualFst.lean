import EPIPaperISexticOriginalCobleActualAChartDualPolynomialReadback
import EPIPaperISexticOriginalAOrderedDifferences

/-! The degree-zero part of our actual dual evaluation is not an
unidentified evaluation: it is the literal original marked branch map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleAChartDualEvaluation_fst_orderedBranch (j : ActualE0BranchIndex) :
    (TrivSqZeroExt.fstHom K K K).comp
      (originalCobleAChartDualEvaluation K
        (originalOrderedABranchParameter K j) (originalOrderedABranchUnit K j)) =
      originalOrderedABranchRead K j := by
  let a := originalOrderedABranchParameter K j
  let h := originalOrderedABranchUnit K j
  let E := originalCobleAChartDualEvaluation K a h
  let X : K[X] := Polynomial.X
  apply actualAChartXZ_same_parameter_hom K
  change (E (aChartT K)).fst = originalOrderedABranchRead K j (aChartT K)
  have hX := actualAChartXZPolynomial_X K
  have e := originalCobleAChartDualEvaluation_polynomial_coefficients K a h X
  have hLeft : (E (aChartT K)).fst = a :=
    (congrArg (fun z : SrcA K => (E z).fst) hX.symm).trans
      ((congrArg (fun z : TrivSqZeroExt K K => z.fst) e).trans (show X.eval a = a from Polynomial.eval_X))
  have hRight : originalOrderedABranchRead K j (aChartT K) = a :=
    (congrArg (fun z : SrcA K => originalOrderedABranchRead K j z) hX.symm).trans
      ((originalOrderedABranchRead_polynomial K j X).trans (show X.eval a = a from Polynomial.eval_X))
  exact hLeft.trans hRight.symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
