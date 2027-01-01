import EPIPaperISexticOriginalCobleWNativeRowGraphRefinement
import EPIPaperISexticOriginalCobleDVRSecondGlobalWIntegral
import EPIActualIntegralCommonOpenStructuralSectionDetection

/-! A true native old graph equation checked on a NONEMPTY physical
overlap controls EVERY actual smaller native row/common canonical
cell refinement, not just opens of the original overlap. Integrality
is the actual original W theorem. The smaller row uses its true
restricted degree-one index and same restricted τ. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenPullbackCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev O (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondActualEveryNativeRowAffine K v U t).val
private abbrev j := originalCobleDVRSecondGlobalWToSecond K v
private abbrev z := originalCobleDVRSecondActualEveryNativeRowOldGenerator K v
private abbrev r {U V : (F K v).affineOpens} (h : V≤U) (x : F K v) (hx : x∈V.val)
    (t : actualReesIndex (I K v U)) := originalCobleDVRSecondNativeRestrictedIndex K v h x hx t

theorem original_Coble_W_native_refined_row_graph_from_nonempty_witness
    {U V : (F K v).affineOpens} (h : V≤U) (x : F K v) (hx : x∈V.val)
    (t tτ : actualReesIndex (I K v U))
    {T S C : (W K v).Opens} (hT : T≤(j K v)⁻¹ᵁ O K v U t)
    (hS : S≤(j K v)⁻¹ᵁ O K v V (r K v h x hx t))
    (hC : T≤C) (hSC : S≤C) (hNonempty : (T : Set (W K v)).Nonempty)
    (g : Γ(W K v,C))
    (hGraph : (W K v).presheaf.map (homOfLE hT).op ((j K v).app (O K v U t) (z K v U t tτ)) =
      (W K v).presheaf.map (homOfLE hC).op g) :
    (W K v).presheaf.map (homOfLE hS).op
        ((j K v).app (O K v V (r K v h x hx t)) (z K v V (r K v h x hx t) (r K v h x hx tτ))) =
      (W K v).presheaf.map (homOfLE hSC).op g := by
  let _ : IsIntegral (W K v) := originalCobleDVRSecondGlobalW_isIntegral K v
  let s := r K v h x hx t
  let l := original_Coble_W_native_row_affine_restriction_le K v h t s rfl
  let hS' := hS.trans ((j K v).preimage_mono l)
  have hG := actual_integral_structure_sections_equal_on_every_refinement
    hT hC hNonempty ((j K v).app (O K v U t) (z K v U t tτ)) g hGraph hS' hSC
  exact original_Coble_W_native_refined_row_graph_equation K v h x hx t tτ
    (le_rfl : S≤S) hS' hS hSC g hG

end EPIPaperISexticProj.E0AlgebraicSpecialization
