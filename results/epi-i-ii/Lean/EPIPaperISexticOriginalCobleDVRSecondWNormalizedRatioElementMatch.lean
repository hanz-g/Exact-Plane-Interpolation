import AuditEPIPaperISexticOriginalCobleDVRSecondWNativeNormalizedOverlapDataSplitLiteral
import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapRatioElementEvaluation

/-! The normalized target overlap uses the exact native closed ratio element, by its
independently checked literal field and the independently certified fixed coordinate
evaluations. No proof of the original scalar expression is repeated. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeProductFrameReplacement EPI.ActualAffineOpenPullbackCoefficient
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



attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion
set_option maxRecDepth 1600 in
theorem original_Coble_W_normalized_overlap_ratio_is_fixed_native_element
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (d q : ℕ)
    (ht : H K v U t s ≤ V K v U t) (hs : H K v U t s ≤ V K v U s)
    (e₀ : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (e₁ : O (V K v U s).toScheme ≅ (M K v d q).restrict (V K v U s).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U t d q e₀)
    (b₁ : OriginalCobleNativeExtendingProductSection K v U s d q e₁) :
    let D := originalCobleWNativeNormalizedOverlapDataSplit K v U t s d q ht hs e₀ e₁ b₀ b₁
    let E := originalCobleWNativeOverlapRatioElementData K v U t s
    D.ratio = E.closed :=
  (literal_original_W_normalized_split_has_same_raw_frames K v U t s
    d q ht hs e₀ e₁ b₀ b₁).2.2.2.2.trans
      (original_Coble_W_native_ratio_element_uses_original_scalar K v U t s).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
