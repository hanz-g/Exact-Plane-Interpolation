import BiranIINativeFormalEulerContrastAssembly
import EPIPaperIActualPlaneChartZeroNativeScheme
import EPIActualNativeFrameTransport
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

/-! Actual unmarked original Fin3 plane nonnegative line input, kept
separate from all marked Euler applications. -/
namespace BiranII.OriginalPlaneNonnegativeEulerInputs
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open BiranII.PhysicalChosenResidueFormalEulerContrast
open EPIShared.NativeOriginalSignedPlaneHigherZero
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_plane_nonnegative_cofinal (d : ℕ) :
    HasNativeCofinalFrames (Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) (d : ℤ)) := by
  let xs : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  let G := EPIPaperI.ActualPlaneChartZero.grade k
  have hx (a : Fin 3) : xs a ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule a
  have hCov : (⨆ a, Proj.basicOpen G (xs a)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G xs (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  exact proj_hasNativeCofinalFrames xs hx hCov (d : ℤ)


theorem actual_original_plane_nonnegative_higher_zero (d i : ℕ) :
    let _ : (originalPlane k).Over (Spec (CommRingCat.of k)) :=
      ⟨Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)⟩
    Subsingleton (Cohomology (Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) (d : ℤ)) (i+2)) :=
  actual_original_signed_plane_higher_zero k (d : ℤ) (by omega) i


theorem actual_original_plane_nonnegative_euler (d : ℕ) :
    let P := originalPlane k
    let _ : P.Over (Spec (CommRingCat.of k)) :=
      ⟨Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)⟩
    let D := Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) (d : ℤ)
    ∀ N : ℕ, eulerCharBelow k P D (N+2) = ((d+2).choose 2 : ℤ) :=
  actual_native_nonnegative_plane_base_euler k d

end
end BiranII.OriginalPlaneNonnegativeEulerInputs
