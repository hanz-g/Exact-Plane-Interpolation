import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaPairedAxisCover
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaAAxesNativeBasis
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedOffAAxisNativeBasis

/-! Each true paired-axis patch of actual Gamma carries its genuine
first-family regular pair and two native included Euler classes.
Their basis property is the already verified (Q,P,off-A T) result.
No abstract local free module or new geometric frame is selected. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev I := originalCobleDVRSecondCenter K (v K)
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K)).obj (I K).sheaf
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
variable (A : D K) (r : Q K A) (s : P K A r)
private abbrev C (b : Bool) := OriginalCobleDVRSecondActualBalancedGammaAxisPatch K A r s b
private abbrev V {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchAffine K A r s S
private abbrev W {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchOpen K A r s S

def originalCobleDVRSecondActualBalancedGammaPatchPair {b : Bool} :
    C K A r s b → OriginalCobleDVRSecondCentralPairIndex K (v K)
  | .finite _ _ => originalCobleDVRSecondActualGammaAConormalFinitePair K A r
  | .reciprocal _ _ => originalCobleDVRSecondActualGammaAConormalReciprocalPair K A r s
  | .offA T _ => T.r

theorem original_Coble_DVR_second_actual_balanced_Gamma_patch_pair_open
    {b : Bool} (S : C K A r s b) :
    (originalCobleDVRSecondActualBalancedGammaPatchPair K A r s S).U=V K A r s S := by
  cases S <;> rfl

def originalCobleDVRSecondActualBalancedGammaPatchClass
    {b : Bool} (S : C K A r s b) (i : Fin 2) : Γ(M K,W K A r s S) := by
  cases S with
  | finite hb X =>
    exact originalCobleDVRSecondActualNativeConormalClass K (v K) (U K A)
      ⟨(X i).index.val,(X i).index.property.1⟩
  | reciprocal hb X =>
    exact originalCobleDVRSecondActualNativeConormalClass K (v K) (U K A)
      ⟨(X i).index.val,(X i).index.property.1⟩
  | offA T X =>
    exact originalCobleDVRSecondActualNativeConormalClass K (v K) T.r.U
      ⟨(X i).index.val,(X i).index.property.1⟩

/-- Both paired patch classes are a genuine structural-ring basis on
this actual affine Gamma open. Restriction to cofinal smaller opens
will use the original pair refinement, not a change of frame. -/
theorem original_Coble_DVR_second_actual_balanced_Gamma_patch_native_basis
    {b : Bool} (S : C K A r s b) :
    Function.Bijective (fun a : Γ(G K,W K A r s S) × Γ(G K,W K A r s S) =>
      a.1 • originalCobleDVRSecondActualBalancedGammaPatchClass K A r s S 0+
      a.2 • originalCobleDVRSecondActualBalancedGammaPatchClass K A r s S 1) := by
  cases S with
  | finite hb X =>
    exact original_Coble_DVR_second_actual_balanced_GammaA_finite_native_basis K A r X
  | reciprocal hb X =>
    exact original_Coble_DVR_second_actual_balanced_GammaA_reciprocal_native_basis K A r s X
  | offA T X =>
    exact original_Coble_DVR_second_actual_balanced_offA_axis_native_basis K b T X

end EPIPaperISexticProj.E0AlgebraicSpecialization
