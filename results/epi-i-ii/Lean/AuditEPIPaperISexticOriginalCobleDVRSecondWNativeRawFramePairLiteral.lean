import EPIPaperISexticOriginalCobleDVRSecondWNativeRawFramePair
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeProductFrameReplacement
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
theorem literal_original_W_native_raw_pair_keeps_actual_chart_frames
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (d q : ℕ)
    (S : (X K v).Opens) (h : S ≤ V K v U t)
    (e : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (b : OriginalCobleNativeExtendingProductSection K v U t d q e) :
    let D := originalCobleWNativeRawFramePair K v U t d q S h e b
    D.ambient = originalCobleDVRSecondW_ambient_raw_frame K v d q S
        (originalCobleNativeExtendingAmbientFrame_on_smaller_open K v U t d q e S h) ∧
    D.target = originalCobleDVRSecondW_target_frame_via_ambient K v d q S
        (originalCobleNativeExtendingProductSection_frame K v U t d q e b S h) := ⟨rfl,rfl⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
