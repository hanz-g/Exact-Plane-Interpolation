import EPI.SeamSmoothFiberEuler

/-! The marked-point condition on normalized vectors implies equality of the actual projective morphisms. -/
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
def evaluation (z : Fin 2 → K) : Bin K →ₐ[K] K :=
  { MvPolynomial.eval z with commutes' := fun x => eval_C x }

theorem read_at (z : Fin 2 → K) (i : Patch) (j : Fin 3) :
    evaluation z (ProjCoordinates.coords K (axis i) j) = vector z i j := by
  rw [MovingForm.same_coords]
  change MvPolynomial.eval z (PlaneOverlap.coordinate i j) = _
  cases i <;> fin_cases j <;> simp [PlaneOverlap.coordinate,vector]

theorem front_at (p : K × K) (j : Fin 3) :
    evaluation (markCoordinate p) (ProjCoordinates.coords K (0 : Fin 3) j) =
      planePoint p j := by
  rw [show (0:Fin 3) = axis .front from rfl,read_at]
  fin_cases j <;> rfl

theorem mark_map (h : MarkedPoint v (vector z i)) :
    ∃ k : Ten, markedPoint (coordsOf v k) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval z)) ≫ inclusion K (axis i) := by
  obtain ⟨k,b,d⟩ := h
  refine ⟨k,?_⟩
  apply (ProjCoordinates.proportional (0 : Fin 3) (evaluation (markCoordinate (v k))) (axis i)
    (evaluation z)).mpr
  refine ⟨Units.mk0 _ b,fun j => ?_⟩
  rw [front_at,read_at]
  exact congrFun d j

end
end EPI.Incidence.Coble.SmoothFiber
