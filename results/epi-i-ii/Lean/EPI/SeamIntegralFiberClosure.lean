import EPI.SeamIntegralFiberBoundary

/-! The plane member is exactly the scheme-theoretic image of the affine equation. -/
namespace EPI.Incidence.Coble.IntegralFiber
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
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
variable {f : Bin K} {n : ℕ}
theorem chart_cancel [Infinite K] (l : f ≠ 0) (e : f.totalDegree = n) (i : Patch) :
    Cancels (ProjCoordinates.coords K (axis i) 0)
      (Hypersurface.equation (ValuedArc.form n f) (axis i)) := by
  rw [MovingForm.same_coords,MovingForm.same_read]
  by_cases h : i = .front
  · subst i
    change Cancels 1 _
    intro x t
    rwa [one_mul] at t
  have t : PlaneOverlap.coordinate i 0 = (X 0 : Bin K) := by
    cases i <;> first | contradiction | rfl
  rw [t]
  exact prime_cancel prime_X (on_boundary l e i h)

theorem plane_closure [Infinite K] (l : f ≠ 0) (e : f.totalDegree = n) :
    close (FiberEquation.member n f) (ProjectiveMarks.front K).opensRange =
      FiberEquation.member n f := by
  have : IsLocallyNoetherian (space K 2) := plane_noetherian K
  apply Hypersurface.unique
  intro k
  obtain ⟨i,rfl⟩ := RelativeCurve.axis_surjective k
  rw [flat_open,FiberEquation.member,Hypersurface.restrict,
    ProjCoordinates.preimage,← Saturation.open_spec]
  have a := principal_closure (chart_cancel l e i) 0
  rw [pow_zero,one_mul] at a
  exact a

theorem image_plane [Infinite K] (l : f ≠ 0) (e : f.totalDegree = n) :
    FiberEquation.member n f = (JacobianOpen.cut f ≫ ProjectiveMarks.front K).ker := by
  calc
    _ = close (FiberEquation.member n f) (ProjectiveMarks.front K).opensRange :=
      (plane_closure l e).symm
    _ = _ := by rw [Saturation.along,FiberEquation.affine_member e.le,cut_ideal,Scheme.Hom.ker_comp]

end
end EPI.Incidence.Coble.IntegralFiber
