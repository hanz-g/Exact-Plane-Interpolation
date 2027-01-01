import EPIPaperISexticOriginalCobleDVRSecondWNativeProductClosedTransition
import EPIActualNativeIdealTimesModuleNamedTensorIso
import EPIActualNativeRegularIdealTensorPowerPullback

/-! The actual original extending target restricted to the genuine W
is the actual pullback of the power of the W ideal, tensored
with the original pre-W extending ambient. This is the literal module,
not the image ideal of the reduced fibre or a new marked family. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualNativeSiteTensorTrivialFactors EPI.ActualNativeFrameTransport
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev j := originalCobleDVRSecondGlobalWToSecond K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev I := (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker
private abbrev J := (j K v).ker
private abbrev M (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K v d q
private abbrev BW (d q : ℕ) := (pullback (w K v)).obj ((pullback (c K v)).obj
  (originalCobleDVRSecondExtendingTarget K v d q))
private abbrev MW (d q : ℕ) := (pullback (w K v)).obj ((pullback (c K v)).obj (M K v d q))

theorem original_coble_actual_W_extending_target_pulled_power_factor
    (d q : ℕ) :
    Nonempty (BW K v d q ≅ siteTensor
      ((pullback (j K v)).obj ((J K v)^q).sheaf) (MW K v d q)) := by
  have hM : HasNativeCofinalFrames (M K v d q) :=
    pullback_hasNativeCofinalFrames (originalCobleDVRSecondGlobalProjection K v) _
      (originalCobleDVRFirstMarkedPlaneTwist_hasNativeCofinalFrames K v d (2*q))
  have hI : RegularPrincipalAroundEveryPoint (I K v) :=
    originalCobleDVRSecondGlobalExceptionalIdeal_regularPrincipal_everywhere K v
  let Jq := (I K v)^q
  let P := pullback (j K v)
  let eProd := actualNativeIdealTimesModuleNamedTensorIso Jq (M K v d q) hM
  obtain ⟨ePull⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames (j K v)
    Jq.sheaf (M K v d q)
    (ideal_hasNativeCofinalFrames Jq (regular_principal_atlas_pow (I K v) hI q)) hM
  let eSame : P.obj Jq.sheaf ≅ P.obj (((J K v)^q).sheaf) :=
    eqToIso (congrArg (fun L : (Y K v).IdealSheafData => P.obj (L^q).sheaf)
      (originalCobleDVRSecondGlobalW_same_kernel K v).symm)
  let eAmbient : MW K v d q ≅ P.obj (M K v d q) :=
    (pullbackComp (w K v) (c K v)).app (M K v d q) ≪≫
    (pullbackCongr (originalCobleDVRSecondGlobalWToCentral_over_ambient K v)).app (M K v d q)
  exact ⟨originalCobleDVRSecondW_target_via_ambient K v d q ≪≫
    P.mapIso eProd.symm ≪≫ ePull ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft (W K v).sheaf
      (N := P.obj (M K v d q)) eSame ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight (W K v).sheaf
      (M := P.obj ((J K v)^q).sheaf) eAmbient.symm⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
