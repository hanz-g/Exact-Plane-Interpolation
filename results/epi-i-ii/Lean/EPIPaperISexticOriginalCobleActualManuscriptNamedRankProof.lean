import EPIPaperISexticOriginalCobleActualManuscriptNamedRankSchema
import EPIPaperISexticOriginalCobleActualManuscriptRankGenericTransfer
import EPIPaperISexticOriginalCobleActualManuscriptNamedRankRepresentativePair
import EPIPaperISexticOriginalCobleActualManuscriptNamedRankQuotientBound

/-! Combine the independently checked generic-to-residue equality with
the actual quotient-to-literal-matrix inequality. The exact original
pair condition remains the same premise. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
open CobleNamedRankScope

theorem original_Coble_actual_named_rank_statement_proof : statement K := by
  intro d t h p w u₀ ht hN hNum eW hPair
  have hG := original_Coble_actual_named_rank_generic_transfer K d t
  have hQ := original_Coble_actual_named_rank_quotient_bound K d t h p w u₀ ht hN hNum eW
    (original_Coble_actual_named_rank_representative_pair K d t h p w u₀ ht hN hPair)
  exact ⟨hG.1,hG.2.1.le.trans hQ⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
