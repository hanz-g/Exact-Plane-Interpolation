import EPIPaperISexticOriginalCobleActualManuscriptNamedRankProps

/-! The full actual original RawRange theorem is consumed only at its
exact domain and q-representative membership type. -/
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

theorem original_Coble_actual_named_rank_representative_mem
    (d t h : ℕ) (eW : NamedIso K d t h) :
    ∀ m : H K d t, Representative K d t m ∈ OriginalCobleOldWeightedPolynomialSpace K h (d/6) t :=
  literal_original_Coble_actual_extending_residue_raw_range K d t h eW

end EPIPaperISexticProj.E0AlgebraicSpecialization
