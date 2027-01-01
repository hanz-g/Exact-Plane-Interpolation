import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitOldFixedSextic
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameRadiusRegular

/-! Literal actual chosen frame A on its exact native t and α*y unit cut. -/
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
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev ρ (A : D K) := originalCobleDVRSecondAffineReduction K (v K) (U K A)
private abbrev s (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
private abbrev F₀ := originalCobleDVRActualGammaAFrameNativeF K

private abbrev P₀ := Proj.basicOpen (originalCobleDVRPlaneGrading K) (originalCobleDVRPlane_X₀ K)
private abbrev hU (A : D K) : (U K A).val≤(originalCobleDVRFirstProjection K (v K))⁻¹ᵁ P₀ K :=
  original_Coble_DVR_unit_cut_le_plane_Xzero K (v K) (C K).t (A.α*A.y)
abbrev originalCobleDVRActualGammaAOldFixedSextic (A : D K) :=
  originalCobleDVRCanonicalNativeGammaUnitOldFixedSextic K (v K) (C K).t (A.α*A.y) (hU K A)
theorem originalCobleDVRActualGammaAOldFixedSextic_native_readback (A : D K) :
    ρ K A (s K A (F₀ K)) = originalCobleDVRActualGammaAOldFixedSextic K A :=
  originalCobleDVRCanonicalNativeGammaUnitOldFixedSextic_read
    K (v K) (C K).t (A.α*A.y) (hU K A)

end EPIPaperISexticProj.E0AlgebraicSpecialization
