import EPI.SeamJacobianOpenResult

/-! Differentiation on any of the three affine charts recovers the two omitted-coordinate partials. -/
namespace EPI.Incidence.Coble.SmoothFiber
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.JacobianOpen
open EPI.Incidence.Coble.PlaneOverlap
variable {K : Type u} [Field K] {P : H 3 K} {n : ℕ}
variable {v : Ten → K × K} {F : Bin K} {a : Div}
variable {i : Patch} {z : Fin 2 → K}
theorem coordinate_derivative (i : Patch) (j : Fin 2) (k : Fin 3) :
    pderiv j (PlaneOverlap.coordinate i k : Bin K) =
      PlaneOverlap.dehom K i (pderiv (PlaneOverlap.free i j) (X k)) := by
  cases i <;> fin_cases j <;> fin_cases k <;>
    simp [PlaneOverlap.coordinate,PlaneOverlap.vector,PlaneOverlap.free,pderiv_X]

theorem derivative (i : Patch) (j : Fin 2) (P : H 3 K) :
    pderiv j (PlaneOverlap.dehom K i P) =
      PlaneOverlap.dehom K i (pderiv (PlaneOverlap.free i j) P) := by
  induction P using MvPolynomial.induction_on with
  | C x => rw [PlaneOverlap.dehom_C,pderiv_C,pderiv_C,map_zero]
  | add F G h k => rw [map_add,map_add,map_add,map_add,h,k]
  | mul_X F k h =>
    rw [map_mul,pderiv_mul,pderiv_mul,map_add,map_mul,map_mul,
      h,PlaneOverlap.dehom_X,coordinate_derivative]

theorem partial_value (i : Patch) (j : Fin 2) (P : H 3 K) (z : Fin 2 → K) :
    eval z (pderiv j (PlaneOverlap.dehom K i P)) =
      eval (vector z i) (pderiv (PlaneOverlap.free i j) P) := by
  rw [derivative,CenterMeet.dehom_value]

end
end EPI.Incidence.Coble.SmoothFiber
