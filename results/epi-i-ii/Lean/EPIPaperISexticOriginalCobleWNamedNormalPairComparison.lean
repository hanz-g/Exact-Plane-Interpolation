import EPIPaperISexticOriginalCobleDVRSecondActualEulerWExceptionalLineO21
import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamCanonicalUnitInverseFrame
import EPIPaperISexticOriginalCobleDVRSecondActualWChosenTauNormalUnit
import EPIActualNativeNormalPairInverseCancellation

/-! One chosen actual iso of the pulled exceptional ideal with the
literal named O(2,1), obtained from the chosen physical tau pairing
and the chosen globally glued seam pairing, retaining inverse native
frame coefficients. The mere Nonempty iso proved previously is not
used as an arbitrary frame calibration. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open OriginalWNativeHomGeometry
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularProductNormalLine
open EPI.ActualSiteTensorSection EPI.ActualNativeLineHomCancellation EPI.ActualOpenDualFrame
open EPI.ActualNativeFrameTransport EPI.ActualNativeNormalPairInverseCancellation
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev W₀ := W K (v K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev j := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev J := (j K).ker
private abbrev D := (originalCobleDVRSecondCentralGammaToW K (v K)).ker
private abbrev N := (pullback (j K)).obj (J K).sheaf
private abbrev L := originalActualEulerSeamPositiveLine K
private abbrev eN := originalActualWChosenTauNormalUnitInverse K (v K)
private abbrev eL := originalActualEulerSeamTensorPositiveLineUnitInverse K

private theorem named_line_frames : HasNativeCofinalFrames (L K) := by
  intro U x hx
  have hx' : x ∈ ⨆ p : Cell.{u}, C K (v K) (z K) p :=
    (lift_cover K (v K) (z K)).ge (Opens.mem_top x)
  obtain ⟨p,hp⟩ := Opens.mem_iSup.mp hx'
  let V := U⊓C K (v K) (z K) p
  let e := originalCobleWNamedBidegreeCellFrame K (v K) (z K) (2 : ℤ) 1 p.1.down p.2.down
  exact ⟨V,inf_le_left,⟨hx,hp⟩,⟨restrictNativeFrame (L K) (homOfLE inf_le_right) e⟩⟩

theorem original_coble_actual_W_named_normal_pair_comparison_exists :
    ∃ e : N K ≅ L K,
      NativeNormalPairInverseCoefficientProperty (D K).sheaf (N K) (L K) (eN K) (eL K) e := by
  have hJ : RegularPrincipalAroundEveryPoint (J K) :=
    (congrArg (fun I : (Y K).IdealSheafData => RegularPrincipalAroundEveryPoint I)
      (originalCobleDVRSecondGlobalW_same_kernel K (v K))).mpr
      (originalCobleDVRSecondGlobalExceptionalIdeal_regularPrincipal_everywhere K (v K))
  have hD : RegularPrincipalAroundEveryPoint (D K) :=
    original_coble_actual_W_seam_ideal_regular_principal_everywhere K (v K)
  have hNf : HasNativeCofinalFrames (N K) :=
    pullback_hasNativeCofinalFrames (j K) (J K).sheaf (ideal_hasNativeCofinalFrames (J K) hJ)
  have hDf : HasNativeCofinalFrames (D K).sheaf :=
    ideal_hasNativeCofinalFrames (D K) hD
  exact actual_native_normal_pair_inverse_cancellation (D K).sheaf (N K) (L K)
    hDf hNf (named_line_frames K) (eN K) (eL K)

def originalActualWNamedNormalPairComparison : N K ≅ L K :=
  Classical.choose (original_coble_actual_W_named_normal_pair_comparison_exists K)

theorem original_coble_actual_W_named_normal_pair_comparison_trace :
    NativeNormalPairInverseCoefficientProperty (D K).sheaf (N K) (L K) (eN K) (eL K)
      (originalActualWNamedNormalPairComparison K) :=
  Classical.choose_spec (original_coble_actual_W_named_normal_pair_comparison_exists K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
