import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeExtendingProductOverlap
import EPIPaperISexticOriginalCobleDVRSecondWGammaHorizontalPullbackFrame

/-! Pull the already-proved ambient product frame transition to the
same original W. We compare the double pullback used by Paper I's
native extending target with the pullback along its actual composite
closed immersion. No injection of the reduced ambient inclusion is
assumed or used. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace BiranII
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualHorizontalPullbackFrame
open scoped AlgebraicGeometry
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
private abbrev Uₒ (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s

def originalCobleDVRSecondW_target_via_ambient (d q : ℕ) :
    BW K v d q ≅ (pullback (f K v)).obj (B K v d q) :=
  (pullbackComp (w K v) (c K v)).app (B K v d q) ≪≫
    (pullbackCongr (originalCobleDVRSecondGlobalWToCentral_over_ambient K v)).app (B K v d q)

abbrev originalCobleDVRSecondW_target_frame_via_ambient (d q : ℕ) (U : (X K v).Opens)
    (e : O U.toScheme ≅ (B K v d q).restrict U.ι) :
    O (f K v ⁻¹ᵁ U).toScheme ≅ (BW K v d q).restrict (f K v ⁻¹ᵁ U).ι :=
  comparedPullbackFrame (f K v) U (B K v d q) (BW K v d q)
    (originalCobleDVRSecondW_target_via_ambient K v d q) e

theorem originalCobleDVRSecondW_native_product_frame_transition_via_ambient
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (d q : ℕ)
    (ht : Uₒ K v U t s ≤ V K v U t)
    (hs : Uₒ K v U t s ≤ V K v U s)
    (e₀ : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (e₁ : O (V K v U s).toScheme ≅ (M K v d q).restrict (V K v U s).ι)
    (a₀ : OriginalCobleNativeExtendingProductSection K v U t d q e₀)
    (a₁ : OriginalCobleNativeExtendingProductSection K v U s d q e₁)
    (r : Γ((Uₒ K v U t s).toScheme,⊤))
    (hm : (originalCobleNativeExtendingAmbientFrame_on_smaller_open
        K v U s d q e₁ (Uₒ K v U t s) hs).hom =
      (O (Uₒ K v U t s).toScheme).globalSectionsSmul r ≫
      (originalCobleNativeExtendingAmbientFrame_on_smaller_open K v U t d q e₀ (Uₒ K v U t s) ht).hom) :
    let H := Uₒ K v U t s
    let C := originalCobleDVRSecondGlobalAmbientNativeOverlapCoordinates K v U t s
    let z := H.topIso.inv (C.inv (reesOverlapLeftRing (I K v U) t s
      (reesChartRatio (I K v U) t s)))
    let W := f K v ⁻¹ᵁ H
    let b₀ := originalCobleNativeExtendingProductSection_frame K v U t d q e₀ a₀ H ht
    let b₁ := originalCobleNativeExtendingProductSection_frame K v U s d q e₁ a₁ H hs
    (originalCobleDVRSecondW_target_frame_via_ambient K v d q H b₁).hom =
      (O W.toScheme).globalSectionsSmul ((morphismRestrict (f K v) H).appTop (z^q*r)) ≫
        (originalCobleDVRSecondW_target_frame_via_ambient K v d q H b₀).hom := by
  exact comparedPullbackFrame_transition _ _ _ _
    (originalCobleDVRSecondW_target_via_ambient K v d q) _ _ _
    (originalCobleNativeExtendingProductFrame_transition_on_actual_overlap
      K v U t s d q ht hs e₀ e₁ a₀ a₁ r hm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
