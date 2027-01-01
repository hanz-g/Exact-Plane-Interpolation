import EPIActualNativeFrameTransport
import EPIPaperISexticOriginalCobleDVRFirstExceptionalPowerAtlas
import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingModules

/-! Actual source frames and the original relative plane degree-one twist cover. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleDVRPlaneTwist_hasNativeCofinalFrames (n : ℤ) :
    HasNativeCofinalFrames (Proj.twistingSheaf (originalCobleDVRPlaneGrading K) n) := by
  let G := originalCobleDVRPlaneGrading K
  let Y : Fin 3 → MvPolynomial (Fin 3) (PowerSeries K) := MvPolynomial.X
  have hY (i : Fin 3) : Y i ∈ G 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ i)
  have hC : (⨆ i, Proj.basicOpen G (Y i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G Y (MvPolynomial.irrelevant_eq_span_X (Fin 3) (PowerSeries K)).le
  exact proj_hasNativeCofinalFrames Y hY hC n

theorem originalCobleDVRSecondExtendingSource_hasNativeCofinalFrames (t : ℕ) :
    HasNativeCofinalFrames (originalCobleDVRSecondExtendingSource K v t) :=
  pullback_hasNativeCofinalFrames (originalCobleDVRSecondGlobalProjection K v) _
    (ideal_hasNativeCofinalFrames _ (originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere K v t))


end EPIPaperISexticProj.E0AlgebraicSpecialization
