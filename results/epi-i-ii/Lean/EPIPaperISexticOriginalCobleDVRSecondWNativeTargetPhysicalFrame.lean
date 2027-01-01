import AuditEPIPaperISexticOriginalCobleDVRSecondWNativeRawFramePairLiteral
import EPIPaperISexticOriginalCobleDVRSecondWNativeRawAmbientFrameRestriction
import EPIPaperISexticOriginalCobleDVRSecondWNativeRawTargetFrameRestriction

/-! One normalized native target frame on an arbitrary physical smaller
W open, obtained from the actual full principal-chart raw frames and
the chosen canonical ambient frame there. Restricting through a true
intermediate ambient overlap gives the same actual frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeProductFrameReplacement
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.ActualNativeLaurentChartReadback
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



private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v

def originalCobleWNativeTargetFrameOnPhysicalOpen
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (d q : ℕ)
    (e : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (b : OriginalCobleNativeExtendingProductSection K v U t d q e)
    (S : (W K v).Opens) (h : S ≤ (f K v) ⁻¹ᵁ V K v U t)
    (c' : O S.toScheme ≅ (MW K v d q).restrict S.ι) :
    O S.toScheme ≅ (BW K v d q).restrict S.ι :=
  replaceNativeProductHorizontalFrame
    (restrictNativeFrame (MW K v d q) (homOfLE h)
      (originalCobleDVRSecondW_ambient_raw_frame K v d q (V K v U t) e)) c'
    (restrictNativeFrame (BW K v d q) (homOfLE h)
      (originalCobleDVRSecondW_target_frame_via_ambient K v d q (V K v U t)
        (frameIso (B K v d q) (V K v U t) b.value b.basis)))

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_target_physical_frame_via_intermediate
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (d q : ℕ)
    (R : (X K v).Opens) (hR : R ≤ V K v U t)
    (e : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (b : OriginalCobleNativeExtendingProductSection K v U t d q e)
    (S : (W K v).Opens) (l : S ≤ (f K v) ⁻¹ᵁ R)
    (c' : O S.toScheme ≅ (MW K v d q).restrict S.ι) :
    let D := originalCobleWNativeRawFramePair K v U t d q R hR e b
    replaceNativeProductHorizontalFrame
      (restrictNativeFrame (MW K v d q) (homOfLE l) D.ambient) c'
      (restrictNativeFrame (BW K v d q) (homOfLE l) D.target) =
    originalCobleWNativeTargetFrameOnPhysicalOpen K v U t d q e b S
      (l.trans ((f K v).preimage_mono hR)) c' := by
  let D := originalCobleWNativeRawFramePair K v U t d q R hR e b
  let h := (f K v).preimage_mono hR
  let A := originalCobleDVRSecondW_ambient_raw_frame K v d q (V K v U t) e
  let B' := originalCobleDVRSecondW_target_frame_via_ambient K v d q (V K v U t)
    (frameIso (B K v d q) (V K v U t) b.value b.basis)
  obtain ⟨hA,hB⟩ := literal_original_W_native_raw_pair_keeps_actual_chart_frames K v U t d q R hR e b
  have ha : D.ambient = restrictNativeFrame (MW K v d q) (homOfLE h) A :=
    hA.trans (original_Coble_W_native_raw_ambient_frame_restrict K v U t d q R hR e)
  have hb : D.target = restrictNativeFrame (BW K v d q) (homOfLE h) B' :=
    hB.trans (original_Coble_W_native_raw_target_frame_restrict K v U t d q R hR e b)
  have ha' := (congrArg (restrictNativeFrame (MW K v d q) (homOfLE l)) ha).trans
    (actual_over_site_frame_restrict_nested (MW K v d q) l h A)
  have hb' := (congrArg (restrictNativeFrame (BW K v d q) (homOfLE l)) hb).trans
    (actual_over_site_frame_restrict_nested (BW K v d q) l h B')
  exact congrArg₂ (fun u z => replaceNativeProductHorizontalFrame u c' z) ha' hb'

end EPIPaperISexticProj.E0AlgebraicSpecialization
