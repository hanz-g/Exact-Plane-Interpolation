import EPIPaperISexticOriginalCobleDVRSecondExtendingTargetOldProducts
import EPIActualNativeTopSquareModuleSection
/-! Literal old pulled twist iso comparison, independently of all native section values. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev p := originalCobleDVRFirstProjection K v
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev j := originalCobleDVROldToFirst K v
private abbrev σ := originalCobleDVRPlaneCut K
private abbrev M (d : ℕ) := Proj.twistingSheaf (originalCobleDVRPlaneGrading K) (d : ℤ)
private abbrev N (d : ℕ) := Proj.twistingSheaf (planeGrade K) (d : ℤ)

theorem original_coble_actual_old_pulled_twist_square_comparison (d : ℕ) :
    originalCobleDVRFirstPulledPlaneTwist_old_actual_iso K v d =
      actualNativeTopSquareModuleIso (p K v) (j K v) (p₀ K) (σ K)
        (originalCobleDVROldToFirst_over_plane K v) (M K d) (N K d)
        (originalCobleDVRPlaneTwistingCut_positive_iso K d) := by
  unfold originalCobleDVRFirstPulledPlaneTwist_old_actual_iso actualNativeTopSquareModuleIso; rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
