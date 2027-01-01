import EPIPaperISexticOriginalCobleDVRActualGammaAFrameUnitSections
import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitFixedSexticRead
import EPIPaperISexticOriginalCobleDVRFirstAffineNativeRestriction
import EPIPaperISexticOriginalCobleDVRFirstPhysicalUnitCutFramePrerequisites

/-! The single chosen moving Euler frame's corrected residual holds on
every smaller physical first-family affine meeting the common plane
opening. The F and τ here are the literal original relative plane and
DVR sections, and its G, F and τ belong to the very same second centre. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees HomogeneousLocalization BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev B := originalCobleActualGammaAFiniteEulerRing K (C K)
private abbrev ψ := originalCobleActualGammaAFiniteEulerCoeff K (C K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
abbrev originalCobleDVRActualGammaAFrameNativeTau := originalCobleDVRReesAwayCoeff K (v K) (d K)
  (MvPolynomial.C (PowerSeries.X : PowerSeries K))
abbrev originalCobleDVRActualGammaAFrameNativeRadius := originalCobleDVRReesAwayCoeff K (v K) (d K) (C K).t.val
abbrev originalCobleDVRActualGammaAFrameNativeF := originalCobleDVRReesAwayCoeff K (v K) (d K)
  ((MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)) (literalOriginalY0Equation K))
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev u₀ := originalCobleDVRActualGammaAFrameNativeRadius K
private abbrev F₀ := originalCobleDVRActualGammaAFrameNativeF K
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev X₀ := originalCobleDVRPlane_X₀Open K

abbrev originalCobleDVRActualGammaAFrameCommonSection
    (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) : B K →+* Γ(Y K,V.val) :=
  (originalCobleDVRSecondAffineRestriction K (v K) hV).hom.comp
    (originalCobleDVRActualGammaAFrameUnitSection K A)

theorem originalCobleDVRActualGammaAFrameCommon_actual_tau_read (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :
    originalCobleDVRActualGammaAFrameCommonSection K A V hV (τ K)=
      originalCobleDVRSecondAffineTau K (v K) V := by
  let s := originalCobleDVRActualGammaAFrameUnitSection K A
  let res := originalCobleDVRSecondAffineRestriction K (v K) hV
  have htn : s (τ K)=originalCobleDVRSecondAffineTau K (v K) (U K A) :=
    originalCobleDVRCanonicalNativeGammaUnitOpen_actual_tau K (v K) (C K).t (A.α*A.y)
  exact
    (congrArg res htn).trans (originalCobleDVRSecondAffineTau_actual_restriction K (v K) hV)


end EPIPaperISexticProj.E0AlgebraicSpecialization
