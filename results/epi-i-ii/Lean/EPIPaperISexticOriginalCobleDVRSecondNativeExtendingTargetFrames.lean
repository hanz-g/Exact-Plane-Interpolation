import EPIActualIdealTimesModuleCofinalFrame
import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingSourceFrames
import EPIPaperISexticOriginalCobleDVRSecondGlobalExceptionalRegularAtlas

/-! Genuine cofinal frames of both extending modules on the same
original global second Rees. The target is the true W-ideal power
times the original pulled first ideal-times-plane-twist module. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)


theorem originalCobleDVRFirstMarkedPlaneTwist_hasNativeCofinalFrames (d m : ℕ) :
    HasNativeCofinalFrames (originalCobleDVRFirstMarkedPlaneTwist K v d m) :=
  idealTimes_hasNativeCofinalFrames _ _
    (pullback_hasNativeCofinalFrames (originalCobleDVRFirstProjection K v) _
      (originalCobleDVRPlaneTwist_hasNativeCofinalFrames K (d : ℤ)))
    (originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere K v m)

theorem originalCobleDVRSecondExtendingTarget_hasNativeCofinalFrames (d q : ℕ) :
    HasNativeCofinalFrames (originalCobleDVRSecondExtendingTarget K v d q) :=
  idealTimes_hasNativeCofinalFrames _ _
    (pullback_hasNativeCofinalFrames (originalCobleDVRSecondGlobalProjection K v) _
      (originalCobleDVRFirstMarkedPlaneTwist_hasNativeCofinalFrames K v d (2*q)))
    (originalCobleDVRSecondGlobalExceptionalPower_regularPrincipal_everywhere K v q)

end EPIPaperISexticProj.E0AlgebraicSpecialization
