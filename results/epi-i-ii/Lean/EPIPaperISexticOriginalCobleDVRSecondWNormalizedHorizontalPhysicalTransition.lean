import EPIPaperISexticOriginalCobleDVRSecondWNormalizedHorizontalPhysicalScalar
import AuditEPIActualNativeNormalizedProductBranchRefinementLiteral

/-! Exact actual normalized native target transition on a smaller physical horizontal common
open. Invoke the canonical signed ambient pair branch theorem with the exact actual native
scalar. -/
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
private abbrev e := originalCobleDVRSecondAxisNativeToBinary K v
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

set_option maxRecDepth 1600 in
theorem original_Coble_W_normalized_horizontal_physical_transition
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (d q : ℕ)
    (ht : H K v U t s ≤ V K v U t) (hs : H K v U t s ≤ V K v U s)
    (e₀ : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (e₁ : O (V K v U s).toScheme ≅ (M K v d q).restrict (V K v U s).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U t d q e₀)
    (b₁ : OriginalCobleNativeExtendingProductSection K v U s d q e₁)
    (B : (Proj (grade K)).Opens) (hB : ⊤ ≤ (e K v U) ⁻¹ᵁ B)
    (hZ : B ≤ Xo K 1) (hX : B ≤ Xo K 0)
    (a : Γ(F K v,U.val))
    (hq : Ideal.Quotient.mk (I K v U) a =
      originalCobleDVRSecondAxisNativePolyRead K v U B hB 1 hZ Polynomial.X)
    (hRows : s.val-a^2*t.val ∈ (I K v U)^2)
    (S : (W K v).Opens) (l : S ≤ (f K v) ⁻¹ᵁ H K v U t s)
    (hY : S ≤ (p K v) ⁻¹ᵁ (Xo K 1 ⊓ Xo K 0)) :
    let D := originalCobleWNativeNormalizedOverlapDataSplit K v U t s d q ht hs e₀ e₁ b₀ b₁
    let P := originalCobleWCanonicalAmbientPhysicalPairData K v d q S hY
    (D.upperRefinedFrame l P.upperFrame).hom =
      (O S.toScheme).globalSectionsSmul (↑(P.coordinate^(6*(d : ℤ)-38*(q : ℤ))) : Γ(S.toScheme,⊤)) ≫
        (D.lowerRefinedFrame l P.lowerFrame).hom :=
  literal_actual_normalized_target_horizontal_has_degree_6d_sub_38q d q
    (originalCobleWNativeNormalizedOverlapDataSplit K v U t s d q ht hs e₀ e₁ b₀ b₁) l
    (originalCobleWCanonicalAmbientPhysicalPairData K v d q S hY)
    (original_Coble_W_normalized_horizontal_physical_scalar K v U t s d q ht hs e₀ e₁ b₀ b₁
      B hB hZ hX a hq hRows S l hY)
end EPIPaperISexticProj.E0AlgebraicSpecialization
