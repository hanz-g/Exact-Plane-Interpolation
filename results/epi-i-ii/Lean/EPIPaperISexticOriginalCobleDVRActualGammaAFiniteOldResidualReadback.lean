import EPIPaperISexticOriginalCobleDVRActualGammaAOldFixedSexticReadback
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameOldUnitRadius
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteNativeOldResidualEquation

/-! Assemble exact same original chosen physical Γ_A residual endpoint, no new geometry. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIOneMarkedRees HomogeneousLocalization BiranII
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev ρ (A : D K) := originalCobleDVRSecondAffineReduction K (v K) (U K A)
private abbrev s (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
private abbrev u₀ := originalCobleDVRActualGammaAFrameNativeRadius K
private abbrev F₀ := originalCobleDVRActualGammaAFrameNativeF K

theorem originalCobleDVRActualGammaA_finite_corrected_old_residual (A : D K) (q : Q K A) :
    ρ K A (s K A A.α)*originalCobleDVRActualGammaAOldFixedSextic K A =
      (ρ K A (s K A (u₀ K)))^2*ρ K A q.s.val ∧
    IsUnit (ρ K A (s K A A.α)) ∧ IsRegular (ρ K A (s K A (u₀ K))) := by
  have hF := originalCobleDVRActualGammaAOldFixedSextic_native_readback K A
  have hNative := originalCobleDVRActualGammaA_finite_native_old_residual_equation K A q
  have h := originalCobleDVRActualGammaAFrameOldAlphaRadius K A
  refine ⟨?_,h⟩
  rw [← hF]
  exact hNative

end EPIPaperISexticProj.E0AlgebraicSpecialization
