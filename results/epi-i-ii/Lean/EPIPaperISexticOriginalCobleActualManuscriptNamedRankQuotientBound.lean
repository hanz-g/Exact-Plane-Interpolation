import EPIPaperISexticOriginalCobleActualManuscriptNamedRankRepresentativeMem
import EPIPaperISexticOriginalCobleQuotientManuscriptRankOfRepresentatives

/-! Actual quotient-to-literal-matrix bound, using only the checked
raw membership and a separately expressed representative pair premise.
All polynomial rank work is in the prior generic theorem. -/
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

theorem original_Coble_actual_named_rank_quotient_bound
    (d t h p w : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=d/6+20*h)
    (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ))
    (eW : NamedIso K d t h)
    (hPair : RepresentativePairCondition K d t h p w u₀ ht hN) :
    QuotientBound K d t h p w u₀ := by
  let _ := originalCobleExtensionHomModule K (v K) d t
  let T := (originalCobleExtensionHomTauLinear K (v K) d t).range
  let q := originalCobleActualExtendingResiduePolynomialLinear K d t
  let R : H K d t → WChartRing K := Representative K d t
  have hRep (m : H K d t) : q (Submodule.Quotient.mk m) = R m := rfl
  have hMember : ∀ m : H K d t, R m ∈ OriginalCobleOldWeightedPolynomialSpace K h (d/6) t :=
    original_Coble_actual_named_rank_representative_mem K d t h eW
  exact original_Coble_quotient_finrank_le_manuscript_matrix_of_weighted_representatives K
    T q R (original_Coble_actual_extending_residue_polynomial_injective K d t) hRep
    h (d/6) p t w u₀ ht hN hNum hMember hPair

end EPIPaperISexticProj.E0AlgebraicSpecialization
