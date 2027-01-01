import EPIPaperISexticOriginalCobleWNativeRowOldGeneratorRestriction
import EPIPaperISexticOriginalCobleDVRFirstAffineNativeRestriction
import EPIActualClosedStructuralGraphRestriction

/-! Actual original old τ/row graph equation on the same smaller
first-affine native row, with actual restricted τ index and
true smaller closed W open. No independently chosen generator. -/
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

theorem original_Coble_W_native_refined_row_tau_index
    {U V : (F K v).affineOpens} (h : V≤U) (x : F K v) (hx : x∈V.val)
    (tτ : actualReesIndex (I K v U)) (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U) :
    (r K v h x hx tτ).val=originalCobleDVRSecondAffineTau K v V :=
  (congrArg (originalCobleDVRSecondAffineRestriction K v h).hom hτ).trans
    (originalCobleDVRSecondAffineTau_actual_restriction K v h)

theorem original_Coble_W_native_refined_row_graph_equation
    {U V : (F K v).affineOpens} (h : V≤U) (x : F K v) (hx : x∈V.val)
    (t tτ : actualReesIndex (I K v U))
    {T S C : (W K v).Opens} (hST : S≤T) (hT : T≤(j K v)⁻¹ᵁ O K v U t)
    (hS : S≤(j K v)⁻¹ᵁ O K v V (r K v h x hx t))
    (hC : T≤C) (g : Γ(W K v,C))
    (hGraph : (W K v).presheaf.map (homOfLE hT).op ((j K v).app (O K v U t) (z K v U t tτ)) =
      (W K v).presheaf.map (homOfLE hC).op g) :
    (W K v).presheaf.map (homOfLE hS).op
        ((j K v).app (O K v V (r K v h x hx t)) (z K v V (r K v h x hx t) (r K v h x hx tτ))) =
      (W K v).presheaf.map (homOfLE (hST.trans hC)).op g := by
  let s := r K v h x hx t
  let sτ := r K v h x hx tτ
  let l := original_Coble_W_native_row_affine_restriction_le K v h t s rfl
  have hz := original_Coble_W_native_row_old_generator_restriction K v h t tτ s sτ rfl rfl
  exact actual_closed_structural_graph_restriction (j K v) l hST hT hS hC
    (z K v U t tτ) (z K v V s sτ) g hz hGraph
end EPIPaperISexticProj.E0AlgebraicSpecialization
