import EPIPaperISexticOriginalCobleActualEulerRawPrincipalFrames
/-! Own the same actual raw W source frame and literal closed pullback
natural iso without any canonical frame-value proof in this module. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open BiranII EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A₀ : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A₀
private abbrev C₀ (A₀ : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A₀)
private abbrev j (A₀ : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A₀)
private abbrev I (A₀ : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A₀)
private abbrev T₁ (A₀ : D K) (r : actualReesIndex (I K A₀)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K A₀) r).val
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev i := originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev c : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev M (t : ℕ) := ((originalCobleDVRFirstMarkedExceptionalIdeal K (v K))^t).sheaf
private abbrev N (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev u (A₀ : D K) := originalCobleDVRActualGammaAFrameUnitSection K A₀
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def originalCobleActualWClosedPullbackViaAmbient :
    pullback (i K) ⋙ pullback (w K) ≅ pullback (f K) :=
  pullbackComp (w K) (i K) ≪≫ pullbackCongr (originalCobleDVRSecondGlobalWToCentral_over_ambient K (v K))

def originalCobleActualWRawPhysicalSourceFrame (A₀ : D K)
    (hu : IsRegular (u K A₀)) (r : actualReesIndex (I K A₀)) (t : ℕ)
    (T : (W K).Opens) (hT : T ≤ f K ⁻¹ᵁ T₁ K A₀ r) :
    O T.toScheme ≅ (A K (v K) t).restrict T.ι :=
  restrictNativeFrame (A K (v K) t) (homOfLE hT)
    (comparedPullbackFrame (f K) (T₁ K A₀ r) (N K t) (A K (v K) t)
      ((originalCobleActualWClosedPullbackViaAmbient K).app (N K t))
      (originalCobleActualSecondRawPhysicalSourceFrame K A₀ hu r t))

end EPIPaperISexticProj.E0AlgebraicSpecialization
