import EPIPaperISexticOriginalCobleDVRSecondWReplacedNativeTargetTransition
import EPIActualNativeSectionFrameRestrictionIdentity

/-! Same actual ambient frame, first restricted on the second blow-up and
then compared by the true closed pullback, agrees with the restriction
on the original W. No independent generator is chosen. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeProductFrameReplacement
open EPI.ActualNativeSectionSubopenFrame EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev BW (d q : ℕ) := (pullback (w K v)).obj ((pullback (c K v)).obj (B K v d q))
private abbrev M (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K v d q
private abbrev MW (d q : ℕ) := (pullback (w K v)).obj ((pullback (c K v)).obj (M K v d q))



set_option maxRecDepth 1600 in
theorem original_Coble_W_native_raw_ambient_frame_restrict
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (d q : ℕ)
    (S : (X K v).Opens) (h : S ≤ V K v U t)
    (e : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι) :
    originalCobleDVRSecondW_ambient_raw_frame K v d q S
      (originalCobleNativeExtendingAmbientFrame_on_smaller_open K v U t d q e S h) =
    restrictNativeFrame (MW K v d q) (homOfLE ((f K v).preimage_mono h))
      (originalCobleDVRSecondW_ambient_raw_frame K v d q (V K v U t) e) :=
  (congrArg (originalCobleDVRSecondW_ambient_raw_frame K v d q S)
    (actual_smaller_native_frame_eq_restrict_compatible_frame (M K v d q) h e)).trans
    (compared_pullback_frame_restrict_native (f K v) h (M K v d q) (MW K v d q)
      (originalCobleDVRSecondW_ambient_via_composite K v d q) e).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
