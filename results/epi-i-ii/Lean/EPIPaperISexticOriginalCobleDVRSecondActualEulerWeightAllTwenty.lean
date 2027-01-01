import EPIPaperISexticOriginalCobleDVRSecondActualEulerWeightAtOrderedMark

/-! Every one of the twenty actual points on the literal original W
seam has the branch order forced by extension. The coefficient
isomorphism of the chosen actual corrected g-open is supplied by
the proven same Γ_A construction, not an arbitrary chart input. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K (v K) d t
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))

theorem original_coble_actual_Euler_framed_finite_chart_weight_all_twenty
    (d t : ℕ) (P₀ : P K d t)
    (hP : P₀.affine.inv ≫ P₀.U.ι = originalCobleDVRSecondActualEulerPolynomialCell K 1 0)
    (m : originalCobleDVRSecondExtendingSource K (v K) t ⟶
      originalCobleDVRSecondExtendingTarget K (v K) d (d/6)) :
    ∀ i : ActualE0BranchIndex, (branchParameter K)^t ∣
      branchSeriesMap K (originalCobleEulerAllBranchParameter K i)
        (originalCobleActualWPolynomialReadback K (v K) d t P₀ ((AW K).map m)) := by
  obtain ⟨e,_,he⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso
    K (originalCobleDVRActualEulerChosenFrame K)
  rintro ⟨b,j⟩
  obtain ⟨k,rfl⟩ := originalCobleFinTenOrder.surjective j
  exact original_coble_actual_Euler_framed_finite_chart_at_ordered_mark K d t P₀ hP e he b k m

end EPIPaperISexticProj.E0AlgebraicSpecialization
