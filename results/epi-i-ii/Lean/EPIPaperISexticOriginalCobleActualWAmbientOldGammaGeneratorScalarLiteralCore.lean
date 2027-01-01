import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalar

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage10LiteralScope
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularProductPullback EPI.ActualNativePullbackSections EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-! Independent versions of the 11 literal let-bound actual objects,
    parametrized only by their original arguments. -/
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
abbrev v := originalCobleDVRActualEulerCechArc K
abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
abbrev V₁ (A : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A)
abbrev a := originalCobleActualStrictTransformInclusion K
abbrev V₂ (A : D K) := a K ⁻¹ᵁ (V₁ K A).val
abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
abbrev i := originalCobleDVRSecondCentralToGlobal K (v K)
abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
abbrev g := originalCobleDVRSecondGlobalWToGamma K (v K)
abbrev M (d q : ℕ) := originalCobleDVRFirstMarkedPlaneTwist K (v K) d (2*q)
abbrev N (d q : ℕ) := product ((originalCobleOldExceptionalIdeal K)^(2*q)) (originalCobleOldActualPulledTwist K d)
end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage10LiteralScope
