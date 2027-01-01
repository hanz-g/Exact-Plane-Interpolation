import BiranIIOriginalFiniteFirstMarkedEuler
import BiranIIOriginalPlaneNonnegativeEulerInputs

/-! Specialize the marked Euler computation to the standard twist on the plane. -/
namespace BiranII.OriginalFiniteFirstOrdinaryEuler
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalFirstSmooth
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.SecondCenterDisjointIdealBaseChange
open BiranII.OriginalFiniteFirstMarkedEuler BiranII.OriginalPlaneNonnegativeEulerInputs
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 940000 in
theorem actual_original_finite_first_ordinary_nonnegative_euler
    (p : ι → k × k) (hp : Function.Injective p)
    (nV : ι → ℕ) (d : ℕ) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨originalGlobalFirstGround p⟩
    let L₁ := originalFiniteProjectiveWeightedLine p nV (d : ℤ)
    HasNativeCofinalFrames L₁ ∧
      (∀ i : ℕ, Module.Finite k (Cohomology L₁ i)) ∧
      (∀ i : ℕ, Subsingleton (Cohomology L₁ (i+2))) ∧
      ∀ N : ℕ, eulerCharBelow k Y L₁ (N+2) =
        ((d+2).choose 2 : ℤ) - (BiranII.jetLength nV : ℤ) := by
  classical
  intro Y overY L₁
  let P := originalPlane k
  let πP := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
  let D := Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) (d : ℤ)
  let _ : P.Over (Spec (CommRingCat.of k)) := ⟨πP⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  have h := actual_original_finite_first_marked_euler p hp D
    (actual_original_plane_nonnegative_cofinal k d) nV
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro i
    obtain ⟨e⟩ := h.2.2.1 i
    let _ : Subsingleton (Cohomology D (i+2)) :=
      actual_original_plane_nonnegative_higher_zero k d i
    exact e.injective.subsingleton
  intro N
  exact (h.2.2.2 N).trans (congrArg (fun r : ℤ => r - (BiranII.jetLength nV : ℤ))
    (actual_original_plane_nonnegative_euler k d N))

end
end BiranII.OriginalFiniteFirstOrdinaryEuler
