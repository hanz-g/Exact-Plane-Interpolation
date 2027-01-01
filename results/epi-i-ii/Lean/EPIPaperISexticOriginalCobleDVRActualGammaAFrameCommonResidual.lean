import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonMembership
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonResidualEquation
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
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev u₀ := originalCobleDVRActualGammaAFrameNativeRadius K
private abbrev F₀ := originalCobleDVRActualGammaAFrameNativeF K
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev X₀ := originalCobleDVRPlane_X₀Open K

theorem originalCobleDVRActualGammaAFrameCommon_actual_residual_and_membership
    (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A)
    (W : (originalCobleDVRPlane K).Opens) (h0 : W≤X₀ K) (hW : V.val≤(π K) ⁻¹ᵁ W) :
    let L := originalCobleDVRActualGammaAFrameCommonSection K A V hV
    let F := originalCobleDVRFirstFixedSexticOnAffine K (v K) 0 V W h0 hW
    let G := L (A.α*A.g+A.b*τ K)
    let H := L (A.α*A.H-(u₀ K)^2*A.b)
    let t := originalCobleDVRSecondAffineTau K (v K) V
    L A.α*F-(L (u₀ K))^2*G=t*H ∧
      G∈J K V ∧ F∈J K V ∧ t∈J K V :=
  ⟨originalCobleDVRActualGammaAFrameCommon_actual_residual_equation K A V hV W h0 hW,
    originalCobleDVRActualGammaAFrameCommon_actual_membership K A V hV W h0 hW⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
