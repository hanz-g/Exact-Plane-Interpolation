import EPIPaperISexticOriginalCobleActualBalancedGammaNamedTwistFrames
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaAFullAxisOverlap
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaAYNativeStructureRead

/-! The genuine named O_Gamma(n) native frames on the original two
binary axes change over the full physical Gamma_A by the same moving
ybar^n. Here ybar is the actual chosen native structural-ring value,
proved equal to the pulled X/Z; the scalar unit is not independently
chosen or replaced. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualSignedProjPulledFrames EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev E := (originalCobleStrictTransformIsoSource K).hom
private abbrev A₀ := OriginalCobleDVRActualGammaAEulerFrameData K
variable (A : A₀ K) (r : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev W := (c K)⁻¹ᵁ (U K A).val
private abbrev B := Proj.basicOpen (grade K) (formA K)
private abbrev D (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev Z (b : Bool) := originalCobleActualBalancedGammaAxisOpen K b
private abbrev L (n : ℤ) := originalCobleActualBalancedGammaNamedLine K n
private abbrev z (n : ℤ) (b : Bool) := originalCobleActualBalancedGammaNamedAxisSection K n b
private abbrev hx (i : Fin 2) : MvPolynomial.X i∈grade K 1 := MvPolynomial.isHomogeneous_X K i
omit [CharZero K] [IsAlgClosed K] in
private theorem hBase (i : Fin 2) : B K≤D K i := by
  have h : B K=D K 0⊓D K 1 := originalCobleGammaBinaryCover_A_overlap K
  fin_cases i
  · exact h.le.trans inf_le_left
  · exact h.le.trans inf_le_right

private theorem hW (r : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A) :
    W K A≤(E K)⁻¹ᵁ B K :=
  (original_Coble_DVR_second_actual_GammaA_full_binary_open K A r).le

private theorem hAxis (r : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
    (b : Bool) : W K A≤Z K b := by
  have h : W K A=Z K true⊓Z K false :=
    original_Coble_DVR_second_actual_GammaA_full_binary_axis_overlap K A r
  cases b
  · exact h.le.trans inf_le_right
  · exact h.le.trans inf_le_left

private abbrev ybar : Γ(G K,W K A) :=
  (c K).app (U K A).val (originalCobleDVRActualGammaAFrameUnitSection K A A.y)

def originalCobleActualBalancedGammaNativeYUnit
    (r : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A) : (Γ(G K,W K A))ˣ :=
  nativeProjectedSignedRatioUnit (grade K) (E K) (hx K 1) (hx K 0)
    (B K) (hBase K 1) (hBase K 0) (W K A) (hW K A r)

theorem original_Coble_actual_balanced_Gamma_native_Y_unit_value
    (r : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A) :
    (↑(originalCobleActualBalancedGammaNativeYUnit K A r):Γ(G K,W K A))=ybar K A := by
  change (E K).appLE (B K) (W K A) (hW K A r)
    (originalCobleGammaBinaryHomogeneousCoeff K 1 1 (MvPolynomial.X (0 : Fin 2))
      (hx K 0) (B K) (hBase K 1))=ybar K A
  exact (original_Coble_DVR_second_actual_GammaA_native_y_structure_read K A r).symm

theorem original_Coble_actual_balanced_Gamma_named_axis_transition
    (r : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A) (n : ℕ) :
    (L K (n:ℤ)).presheaf.map (homOfLE (hAxis K A r true)).op (z K (n:ℤ) true) =
      (ybar K A)^n •
      (L K (n:ℤ)).presheaf.map (homOfLE (hAxis K A r false)).op (z K (n:ℤ) false) := by
  let a := originalCobleActualBalancedGammaNativeYUnit K A r
  have hp : (↑(a^(n:ℤ)):Γ(G K,W K A))=(ybar K A)^n := by
    rw [zpow_natCast,Units.val_pow_eq_pow_val,original_Coble_actual_balanced_Gamma_native_Y_unit_value]
  have H := actual_native_signed_model_factor_overlap (grade K) (E K) (n:ℤ)
    (hx K 1) (hx K 0) (Z K false) (Z K true) le_rfl le_rfl
    (B K) (hBase K 1) (hBase K 0) (W K A)
    (hAxis K A r false) (hAxis K A r true) (hW K A r)
  exact H.trans (congrArg (fun b : Γ(G K,W K A) => b •
    (L K (n:ℤ)).presheaf.map (homOfLE (hAxis K A r false)).op (z K (n:ℤ) false)) hp)

end EPIPaperISexticProj.E0AlgebraicSpecialization
