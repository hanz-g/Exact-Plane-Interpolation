import EPIPaperISexticOriginalCobleDVRSecondWNormalizedOrderedVerticalPhysicalScalar
import AuditEPIActualNativeNormalizedProductBranchRefinementLiteral
import EPIPaperISexticOriginalCobleDVRSecondWCanonicalAmbientPhysicalFrameReadback

/-! Actual normalized target frames on one smaller genuine physical
vertical common open have transition z^q, with the actual same chosen
canonical ambient frame and actual named model vertical unit. -/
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
theorem original_Coble_W_normalized_ordered_vertical_physical_transition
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
    (hS : S ≤ HZ K v p_z i j k)
    (hY : S ≤ (p K v) ⁻¹ᵁ Xo K i) :
    let D := originalCobleWNativeNormalizedOverlapDataSplit K v U t s d q ht hs e₀ e₁ b₀ b₁
    let z := Units.map (((W K v).homOfLE hS).appTop.hom.toMonoidHom)
      (originalCobleWNamedBidegreeModelVerticalUnit K v p_z i j k)
    let c := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q i S hY
    (D.upperRefinedFrame l c).hom =
      (O S.toScheme).globalSectionsSmul (↑(z^q) : Γ(S.toScheme,⊤)) ≫
        (D.lowerRefinedFrame l c).hom :=
  literal_actual_normalized_target_vertical_keeps_q q
    (originalCobleWNativeNormalizedOverlapDataSplit K v U t s d q ht hs e₀ e₁ b₀ b₁) l
    (originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q i S hY)
    (Units.map (((W K v).homOfLE hS).appTop.hom.toMonoidHom)
      (originalCobleWNamedBidegreeModelVerticalUnit K v p_z i j k))
    (original_Coble_W_normalized_ordered_vertical_physical_scalar K v p_z U t s d q ht hs e₀ e₁ b₀ b₁ i j k h₀ h S l hS)

end EPIPaperISexticProj.E0AlgebraicSpecialization
