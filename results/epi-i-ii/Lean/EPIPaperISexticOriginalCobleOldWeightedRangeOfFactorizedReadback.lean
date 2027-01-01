import EPIPaperISexticOriginalCobleOldWeightedSpaceMembership
/-! The actual quotient rank needs only two independent coefficient conditions
on an abstract readback function, with the box tested on its genuine
intermediate factor. No dependent native geometry is unfolded here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped Polynomial
set_option autoImplicit false
universe u v w
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_Coble_old_weighted_range_of_factorized_readback {M : Type v} {N : Type w} (h q₀ t : ℕ)
    (r : M → WChartRing K) (a : M → N) (b : N → WChartRing K)
    (hr : r=b ∘ a)
    (hBox : ∀ m : N, b m ∈ coefficientBox K h q₀)
    (hWeight : ∀ m : M, ∀ i : ActualE0BranchIndex, (branchParameter K)^t ∣
      branchSeriesMap K (originalCobleEulerAllBranchParameter K i) (b (a m))) :
    ∀ m : M, r m ∈ OriginalCobleOldWeightedPolynomialSpace K h q₀ t := by
  intro m
  have hm := congrFun hr m
  exact original_Coble_old_weighted_space_mem_of_box_and_divisibilities K h q₀ t (r m)
    (hm.symm ▸ hBox (a m)) (hm.symm ▸ hWeight m)

end EPIPaperISexticProj.E0AlgebraicSpecialization
