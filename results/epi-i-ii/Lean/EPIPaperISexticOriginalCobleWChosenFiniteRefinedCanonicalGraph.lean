import EPIPaperISexticOriginalCobleWChosenFiniteBranchCanonicalGraphWitness
import EPIPaperISexticOriginalCobleWNativeRefinedRowGraphFromNonemptyWitness

/-! The exactly normalized chosen physical finite row has its literal
old τ/g graph equality on EVERY actual smaller native row and canonical
finite cell refinement, from the genuine branch witness and actual W
integrality. No held Y, no hypothetical physical scaling. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A K)
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev J (V : (F K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev O := originalActualEulerSeamCellOpen K 1 0
private abbrev V₀ (V : (F K).affineOpens) (t : actualReesIndex (J K V)) :=
  (originalCobleDVRSecondActualEveryNativeRowAffine K (v K) V t).val
private abbrev r {V : (F K).affineOpens} (h : V≤U K) (x : F K) (hx : x∈V.val)
    (t : actualReesIndex (J K (U K))) := originalCobleDVRSecondNativeRestrictedIndex K (v K) h x hx t
private abbrev z := originalCobleDVRSecondActualEveryNativeRowOldGenerator K (v K)
private abbrev g := originalActualEulerSeamCanonicalGenerator K 1 0
theorem original_Coble_W_chosen_finite_refined_canonical_graph
    (i : ActualE0BranchIndex) {V : (F K).affineOpens}
    (h : V≤U K) (x : F K) (hx : x∈V.val)
    (S : (W K).Opens) (hS : S≤(f K)⁻¹ᵁ V₀ K V (r K h x hx (Q K).s))
    (hC : S≤O K) :
    (W K).presheaf.map (homOfLE hS).op
      ((f K).app (V₀ K V (r K h x hx (Q K).s))
        (z K V (r K h x hx (Q K).s) (r K h x hx (Q K).t))) =
        (W K).presheaf.map (homOfLE hC).op (g K) := by
  obtain ⟨hA,hD,hN,hEq⟩ := original_Coble_W_chosen_finite_branch_canonical_graph_witness K i
  exact original_Coble_W_native_refined_row_graph_from_nonempty_witness K (v K)
    h x hx (Q K).s (Q K).t hA hS hD hC hN (g K) hEq

end EPIPaperISexticProj.E0AlgebraicSpecialization
