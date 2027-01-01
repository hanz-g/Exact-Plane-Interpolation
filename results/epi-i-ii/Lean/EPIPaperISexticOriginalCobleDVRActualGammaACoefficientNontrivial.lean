import EPIPaperISexticOriginalCobleDVRActualGammaAFrameUnitSections

/-! The true chosen Γ_A centre quotient is nontrivial because its exact
same-ring coefficient isomorphism is to the original nonzero binary
A chart, not merely to another unspecified quotient. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIOneMarkedRees HomogeneousLocalization BiranII EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev f (A : D K) := A.α*A.y
private abbrev U (A : D K) := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K (v K) (C K).t (f K A)
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)


theorem original_Coble_DVR_actual_GammaA_centre_coefficient_nontrivial
    (A : D K) : Nontrivial (OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)) := by
  obtain ⟨e,_,_⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K A
  let _ : IsDomain (Localization.Away (Polynomial.X : Polynomial K)) :=
    Localization.Away.isDomain Polynomial.X_ne_zero
  let _ : IsDomain (SrcA K) := Function.Injective.isDomain
    (AChart_gm K).toRingHom (AChart_gm K).injective
  exact e.toEquiv.nontrivial

end EPIPaperISexticProj.E0AlgebraicSpecialization
