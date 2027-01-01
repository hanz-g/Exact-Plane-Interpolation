import EPIPaperISexticOriginalCobleDVRActualGammaAFrameRadiusRegular

/-! Actual alpha unit and already strict actual radius regular on the same physical old affine. -/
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
private abbrev B := originalCobleActualGammaAFiniteEulerRing K (C K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev ρ (A : D K) := originalCobleDVRSecondAffineReduction K (v K) (U K A)
private abbrev s (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
private abbrev u₀ := originalCobleDVRActualGammaAFrameNativeRadius K

theorem originalCobleDVRActualGammaAFrameOldAlpha_unit (A : D K) : IsUnit (ρ K A (s K A A.α)) := by
  let d := A.α*A.y
  let T := Localization.Away d
  let l : B K →+* T := algebraMap _ _
  let e := (originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t d).hom.hom
  have h : IsUnit (l A.α*l A.y) := (congrArg IsUnit (map_mul l A.α A.y)).mp
    (IsLocalization.Away.algebraMap_isUnit (S := T) d)
  have ha : IsUnit (l A.α) := isUnit_of_mul_isUnit_left h
  exact (ha.map e).map (ρ K A)

theorem originalCobleDVRActualGammaAFrameOldAlphaRadius (A : D K) :
    IsUnit (ρ K A (s K A A.α)) ∧ IsRegular (ρ K A (s K A (u₀ K))) :=
  ⟨originalCobleDVRActualGammaAFrameOldAlpha_unit K A,
    originalCobleDVRActualGammaAFrameRadius_old_regular K A⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
