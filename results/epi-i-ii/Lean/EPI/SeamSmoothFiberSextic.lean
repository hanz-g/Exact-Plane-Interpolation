import EPI.SeamSmoothFiberPair

/-! The prescribed sextic on the central marked surface also satisfies the smoothness test, by its two distinct tangents at each node. -/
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
variable {e : FieldOfDefinition →+* K} [CharZero K]

theorem as_mark {A : Fin 3 → K} (r : A ≠ 0) (h : OnMark (Marked.point e) A) :
    MarkedPoint (site (Marked.point e)) A := by
  obtain ⟨j,b⟩ := LocalDisk.mark_cover e _ h
  have q : A = A 0 • planePoint (site (Marked.point e) j) := by
    funext k
    rw [Pi.smul_apply,smul_eq_mul,← b,show planePoint (site (Marked.point e) j) 0 = 1 from rfl,mul_one]
  refine ⟨j,?_,q⟩
  intro t
  exact r (q.trans (by rw [t,zero_smul]))

variable [IsAlgClosed K]

theorem sample_smooth (q : Equation (Marked.point e) P) :
    SmoothMarked (site (Marked.point e)) J (affine P) := by
  have a := (affine_sextic e q).1
  refine ⟨a,fun A h t => as_mark h ?_,fun j i w k => ?_⟩
  · change Singular A (ValuedArc.form 6 (affine P)) at t
    rw [recover_form q.degree] at t
    exact (q.singular_iff (opens e) (point_solves e)).mp t
  exact PlaneBlowup.node (a.order j).1 (nondeg_of_split (split_polar e q j)) i k

end
end EPI.Incidence.Coble.SmoothFiber
