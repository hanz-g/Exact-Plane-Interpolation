import AuditEPIPaperISexticOriginalCobleDVRSecondWNativeNormalizedOverlapDataSplitLiteral
import EPIPaperISexticOriginalCobleDVRSecondWNativeTargetPhysicalFrame

/-! Eliminate the intermediate actual raw overlap from both actual
normalized target branches. The frames in the strict normalized
transition are precisely the actual physical target frames obtained
from the original two principal opens and the chosen ambient frames. -/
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
private abbrev H (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s


private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v

set_option maxRecDepth 1600 in
theorem original_Coble_W_normalized_physical_frames_are_actual
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (d q : ℕ)
    (ht : H K v U t s ≤ V K v U t) (hs : H K v U t s ≤ V K v U s)
    (e₀ : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (e₁ : O (V K v U s).toScheme ≅ (M K v d q).restrict (V K v U s).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U t d q e₀)
    (b₁ : OriginalCobleNativeExtendingProductSection K v U s d q e₁)
    (S : (W K v).Opens) (l : S ≤ (f K v) ⁻¹ᵁ H K v U t s)
    (c₀ c₁ : O S.toScheme ≅ (MW K v d q).restrict S.ι) :
    let D := originalCobleWNativeNormalizedOverlapDataSplit K v U t s d q ht hs e₀ e₁ b₀ b₁
    D.lowerRefinedFrame l c₀ =
      originalCobleWNativeTargetFrameOnPhysicalOpen K v U t d q e₀ b₀ S
        (l.trans ((f K v).preimage_mono ht)) c₀ ∧
    D.upperRefinedFrame l c₁ =
      originalCobleWNativeTargetFrameOnPhysicalOpen K v U s d q e₁ b₁ S
        (l.trans ((f K v).preimage_mono hs)) c₁ := by
  let R := H K v U t s
  obtain ⟨hA₀,hA₁,hB₀,hB₁,_⟩ :=
    literal_original_W_normalized_split_has_same_raw_frames K v U t s d q ht hs e₀ e₁ b₀ b₁
  have ha₀ := congrArg (restrictNativeFrame (MW K v d q) (homOfLE l)) hA₀
  have hb₀ := congrArg (restrictNativeFrame (BW K v d q) (homOfLE l)) hB₀
  have ha₁ := congrArg (restrictNativeFrame (MW K v d q) (homOfLE l)) hA₁
  have hb₁ := congrArg (restrictNativeFrame (BW K v d q) (homOfLE l)) hB₁
  exact ⟨(congrArg₂ (fun a b => replaceNativeProductHorizontalFrame a c₀ b) ha₀ hb₀).trans
      (original_Coble_W_native_target_physical_frame_via_intermediate K v U t d q R ht e₀ b₀ S l c₀),
    (congrArg₂ (fun a b => replaceNativeProductHorizontalFrame a c₁ b) ha₁ hb₁).trans
      (original_Coble_W_native_target_physical_frame_via_intermediate K v U s d q R hs e₁ b₁ S l c₁)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
