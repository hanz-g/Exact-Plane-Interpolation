import EPIPaperISexticOriginalCobleOppositeInversePolynomialLinearMap

/-! The literal old polynomial constraint space is exactly its coefficient
box and twenty original weighted branch divisibilities. Work on an abstract
polynomial to avoid unfolding a native geometric readback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_Coble_old_weighted_space_mem_of_box_and_divisibilities
    (h q t : ℕ) (F : WChartRing K)
    (hBox : F ∈ coefficientBox K h q)
    (hWeight : ∀ i : ActualE0BranchIndex, (branchParameter K)^t ∣
      branchSeriesMap K (originalCobleEulerAllBranchParameter K i) F) :
    F ∈ OriginalCobleOldWeightedPolynomialSpace K h q t :=
  ⟨hBox,hWeight⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
