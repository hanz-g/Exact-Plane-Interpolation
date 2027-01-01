import EPIPaperISexticOriginalCobleDVRSecondWNormalizedRatioElementMatch
import EPIPaperISexticOriginalCobleDVRSecondWNativeRatioOrderedVerticalPhysicalRefinement

/-! Exact actual normalized native target ratio on a smaller physical
vertical edge equals the literal actual named model projected unit.
The exact original ordered native p_z readback supplies h. No additional
choice of scalar or replacement model is used. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSignedProjPulledFrames
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeProductFrameReplacement EPI.ActualAffineOpenPullbackCoefficient
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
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
private abbrev p := originalCobleDVRSecondWToBinaryGamma K v
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

variable (p_z : W K v ⟶ Proj (grade K))
private abbrev C (i j : Fin 2) := originalCobleDVRSecondWActualEulerCell K v p_z i j
private abbrev HZ (i j k : Fin 2) := C K v p_z i j ⊓ C K v p_z i k
private abbrev coord (j k : Fin 2) := Proj.awayToSection (grade K) (MvPolynomial.X j)
  (TauCeti.MvPolynomial.awayXRatio (R := K) j k)

set_option maxRecDepth 1600 in
theorem original_Coble_W_normalized_ordered_vertical_physical_scalar
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (d q : ℕ)
    (ht : H K v U t s ≤ V K v U t) (hs : H K v U t s ≤ V K v U s)
    (e₀ : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (e₁ : O (V K v U s).toScheme ≅ (M K v d q).restrict (V K v U s).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U t d q e₀)
    (b₁ : OriginalCobleNativeExtendingProductSection K v U s d q e₁)
    (i j k : Fin 2)
    (h₀ : (f K v) ⁻¹ᵁ H K v U t s ≤ p_z ⁻¹ᵁ Xo K j)
    (h : (originalCobleWNativeOverlapRatioElementData K v U t s).closed =
      ((f K v) ⁻¹ᵁ H K v U t s).topIso.inv
        (p_z.appLE (Xo K j) ((f K v) ⁻¹ᵁ H K v U t s) h₀ (coord K j k)))
    (S : (W K v).Opens) (l : S ≤ (f K v) ⁻¹ᵁ H K v U t s)
    (hS : S ≤ HZ K v p_z i j k) :
    let D := originalCobleWNativeNormalizedOverlapDataSplit K v U t s d q ht hs e₀ e₁ b₀ b₁
    let z := Units.map (((W K v).homOfLE hS).appTop.hom.toMonoidHom)
      (originalCobleWNamedBidegreeModelVerticalUnit K v p_z i j k)
    ((W K v).homOfLE l).appTop D.ratio = (↑z : Γ(S.toScheme,⊤)) :=
  (congrArg (((W K v).homOfLE l).appTop.hom)
    (original_Coble_W_normalized_overlap_ratio_is_fixed_native_element K v U t s
      d q ht hs e₀ e₁ b₀ b₁)).trans
    (original_Coble_W_native_ratio_ordered_vertical_physical_refine K v p_z U t s i j k h₀ h S l hS)
end EPIPaperISexticProj.E0AlgebraicSpecialization
