import EPIRegularCentreCohomology
import EPIOrdinaryCentre
import EPIExceptionalImage
import EPIActualStructureVanishing
import EPISharedNativeOriginalSignedPlaneHOneZero

/-! Acyclicity of the actual ten-point plane blowup. The twist is
arbitrary for H¹, and degrees ≥ -2 work in all positive degrees. -/
namespace EPI.Incidence.Coble.CentreCohomology
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProperRelativeTwistFrame
open EPIShared.NativeOriginalSignedPlaneHOneZero EPIShared.NativeOriginalSignedPlaneHigherZero
open EPI.ActualNormalConnecting (bundle Acyclic)
open ProjectiveMarks BlowCenter Hartogs
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K] {W : Ten → Fin 2 → K}

theorem plane_pull (d : Separated W) (n : ℤ) (q : ℕ)
    (h : Subsingleton (Cohomology (Twist K n) q)) :
    Subsingleton (Cohomology ((pullback (down W)).obj (Twist K n)) q) := by
  have := plane_noetherian K
  exact pull_vanish (base K) (plane_pairs d)
    (vector (bundle _ (twist_frames K n))) q h

theorem first (d : Separated W) (n : ℤ) :
    Subsingleton (Cohomology ((pullback (down W)).obj (Twist K n)) 1) :=
  plane_pull d n 1 (actual_original_signed_plane_HOne_zero K n)

theorem positive (d : Separated W) (n : ℤ) (e : -2 ≤ n) (q : ℕ) :
    Subsingleton (Cohomology ((pullback (down W)).obj (Twist K n)) (q+1)) := by
  cases q with
  | zero => exact first d n
  | succ q => exact plane_pull d n _ (actual_original_signed_plane_higher_zero K n e q)

theorem acyclic (d : Separated W) : Acyclic (Surface W) := by
  intro q
  let l := (pullback (down W)).mapIso
    (Proj.unitIsoTwistingSheafZero (planeGrading K)).symm ≪≫ EPI.ActualPullbackOpenFrame.pullbackUnitIso (down W)
  exact (Scheme.Modules.subsingleton_cohomology_congr l (q+1)).mp
    (positive d 0 (by decide) q)

end
end EPI.Incidence.Coble.CentreCohomology
