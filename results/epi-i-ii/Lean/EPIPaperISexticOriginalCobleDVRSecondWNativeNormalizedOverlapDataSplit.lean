import EPIPaperISexticOriginalCobleDVRSecondWNativeRawFramePair

/-! Assemble the exact two already-typed actual raw pairs via the already
strict universal physical normalized transition. No new scalar assumption. -/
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
private abbrev H (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s


set_option maxRecDepth 1600 in
def originalCobleWNativeNormalizedOverlapDataSplit
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (d q : ℕ)
    (ht : H K v U t s ≤ V K v U t) (hs : H K v U t s ≤ V K v U s)
    (e₀ : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (e₁ : O (V K v U s).toScheme ≅ (M K v d q).restrict (V K v U s).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U t d q e₀)
    (b₁ : OriginalCobleNativeExtendingProductSection K v U s d q e₁) :
    NativeNormalizedProductOverlapData (MW K v d q) (BW K v d q) (f K v ⁻¹ᵁ H K v U t s) q :=
  normalizedOverlapDataOfUniversalTransition
    (originalCobleWNativeRawFramePair K v U t d q (H K v U t s) ht e₀ b₀)
    (originalCobleWNativeRawFramePair K v U s d q (H K v U t s) hs e₁ b₁)
    (originalCobleDVRSecondWTargetOverlapScalarMap K v U t s
      (originalCobleDVRSecondWTargetOverlapAmbientRatio K v U t s))
    (original_Coble_W_normalized_native_target_transition K v U t s d q ht hs e₀ e₁ b₀ b₁)

end EPIPaperISexticProj.E0AlgebraicSpecialization
