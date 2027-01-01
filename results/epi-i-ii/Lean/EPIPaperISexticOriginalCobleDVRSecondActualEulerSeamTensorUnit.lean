import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamTensorUnitEdges

/-! The actual seam ideal tensored with the literal native named
O(2,1) is globally the unit on the actual original W. Descent
uses exactly the four actual canonical Euler open cells, genuine
full overlap maps and their proved unit transitions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CobleSecondBlowupChart Scheme.Modules
open EPI.ActualSiteTensorSection OriginalWNativeHomGeometry
open EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev W₀ := W K (v K)
private abbrev I := (originalCobleDVRSecondCentralGammaToW K (v K)).ker
private abbrev L := originalActualEulerSeamPositiveLine K
private abbrev T := siteTensor (I K).sheaf (L K)
private abbrev U (p : Cell.{u}) := C K (v K) (z K) p
private abbrev O : (W₀ K).Modules := SheafOfModules.unit (W₀ K).ringCatSheaf
private abbrev F := originalActualEulerSeamTensorFrames K

private def G : NativeCoverFrames (U K) (O K) where
  frame p := (1 : Γ(W₀ K,U K p))
  basis := by
    intro p V hV
    change Function.Bijective (fun r : Γ(W₀ K,V) => r*(W₀ K).presheaf.map (homOfLE hV).op (1 : Γ(W₀ K,U K p)))
    simp only [map_one,mul_one]
    exact Function.bijective_id

private theorem unit_edge (p q : Cell.{u}) :
    let U₀ := U K p⊓U K q
    (G K).on q U₀ inf_le_right=(1 : Γ(W₀ K,U₀)) • (G K).on p U₀ inf_le_left := by
  change (W₀ K).presheaf.map (homOfLE (show U K p⊓U K q≤U K q from inf_le_right)).op (1 : Γ(W₀ K,U K q)) =
      1*(W₀ K).presheaf.map (homOfLE (show U K p⊓U K q≤U K p from inf_le_left)).op (1 : Γ(W₀ K,U K p))
  simp only [map_one,mul_one]

private theorem eq_or_rev (a b : Ax.{u}) : b=a ∨ b=⟨a.down.rev⟩ := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  fin_cases a <;> fin_cases b <;> decide

private theorem row (a k l : Ax.{u}) :
    let V := U K (a,k)⊓U K (a,l)
    ∃ r : Γ(W₀ K,V),
      (F K).on (a,l) V inf_le_right=r • (F K).on (a,k) V inf_le_left ∧
      (G K).on (a,l) V inf_le_right=r • (G K).on (a,k) V inf_le_left := by
  rcases eq_or_rev k l with h|h
  · subst l
    exact ⟨1,(one_smul _ _).symm,unit_edge K (a,k) (a,k)⟩
  · subst l
    rcases a with ⟨a⟩
    rcases k with ⟨k⟩
    exact ⟨1,(original_actual_Euler_seam_tensor_vertical K a k).trans (one_smul _ _).symm,
      unit_edge K (⟨a⟩,⟨k⟩) (⟨a⟩,⟨k.rev⟩)⟩

private theorem column (a b l : Ax.{u}) :
    let V := U K (a,l)⊓U K (b,l)
    ∃ r : Γ(W₀ K,V),
      (F K).on (b,l) V inf_le_right=r • (F K).on (a,l) V inf_le_left ∧
      (G K).on (b,l) V inf_le_right=r • (G K).on (a,l) V inf_le_left := by
  rcases eq_or_rev a b with h|h
  · subst b
    exact ⟨1,(one_smul _ _).symm,unit_edge K (a,l) (a,l)⟩
  · subst b
    rcases a with ⟨a⟩
    rcases l with ⟨l⟩
    exact ⟨1,(original_actual_Euler_seam_tensor_horizontal K a l).trans (one_smul _ _).symm,
      unit_edge K (⟨a⟩,⟨l⟩) (⟨a.rev⟩,⟨l⟩)⟩

theorem original_actual_Euler_seam_tensor_all_pair_transitions :
    SameNativeFrameTransitions (F K) (G K) :=
  sameNativeFrameTransitions_of_rectangular_edges (F K) (G K)
    (OriginalWNativeHomGeometry.mixed K (v K) (z K)) (row K) (column K)

/-- Actual graph divisor line times genuine O(2,1) is trivial. -/
def originalActualEulerSeamTensorPositiveLineUnitIso : T K ≅ O K :=
  globalFrameIso (F K) (G K) (lift_cover K (v K) (z K))
    (original_actual_Euler_seam_tensor_all_pair_transitions K)

/-- Exact readback of the chosen glued unit on every smaller actual
Euler open, not merely existence of a line isomorphism. -/
theorem original_actual_Euler_seam_tensor_unit_frame_value
    (p : Cell.{u}) (V : (W₀ K).Opens) (hV : V≤U K p) (r : Γ(W₀ K,V)) :
    (originalActualEulerSeamTensorPositiveLineUnitIso K).hom.app V
      (r • (F K).on p V hV)=r := by
  have h := globalFrameIso_on_chart (F K) (G K) (lift_cover K (v K) (z K))
    (original_actual_Euler_seam_tensor_all_pair_transitions K) p V hV r
  change (originalActualEulerSeamTensorPositiveLineUnitIso K).hom.app V
      (r • (F K).on p V hV) =
    r * (W₀ K).presheaf.map (homOfLE hV).op (1 : Γ(W₀ K,U K p)) at h
  exact h.trans (by rw [map_one,mul_one])

end EPIPaperISexticProj.E0AlgebraicSpecialization
