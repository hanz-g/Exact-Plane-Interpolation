import EPIPaperISexticOriginalCobleDVRSecondWReplacedNativeTargetTransition
import EPIActualNativeSectionFrameRestrictionIdentity

/-! Same actual native included product section: its target frame on
a smaller physical second open pulls back to the literal restriction
of the original target frame on W. -/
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
theorem original_Coble_W_native_raw_target_frame_restrict
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (d q : ℕ)
    (S : (X K v).Opens) (h : S ≤ V K v U t)
    (e : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (b : OriginalCobleNativeExtendingProductSection K v U t d q e) :
    originalCobleDVRSecondW_target_frame_via_ambient K v d q S
      (originalCobleNativeExtendingProductSection_frame K v U t d q e b S h) =
    restrictNativeFrame (BW K v d q) (homOfLE ((f K v).preimage_mono h))
      (originalCobleDVRSecondW_target_frame_via_ambient K v d q (V K v U t)
        (frameIso (B K v d q) (V K v U t) b.value b.basis)) :=
  (congrArg (originalCobleDVRSecondW_target_frame_via_ambient K v d q S)
    (actual_smaller_native_frame_eq_restrict_section_frame (B K v d q) h b.value b.basis)).trans
    (compared_pullback_frame_restrict_native (f K v) h (B K v d q) (BW K v d q)
      (originalCobleDVRSecondW_target_via_ambient K v d q)
      (frameIso (B K v d q) (V K v U t) b.value b.basis)).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
