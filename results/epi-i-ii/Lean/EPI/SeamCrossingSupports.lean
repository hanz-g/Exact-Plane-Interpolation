import EPI.SeamCrossingProjective

/-! Transport of vanishing and projective coordinates at specializations of arbitrary scheme points. -/
namespace EPI.Incidence.Coble.Crossing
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
open EPI.Incidence.Coble.MarkedMeet
variable {K : Type u} [Field K] {v : Ten → K × K} {a b : Div}
variable {f g : Bin K} {z : Fin 2 → K}
theorem pull_support {X Y : Scheme.{u}} (j : Y ⟶ X)
    (I : X.IdealSheafData) {y : Y} (h : j y ∈ I.support) :
    y ∈ (I.comap j).support := by
  rw [support_comap]
  exact h

theorem vanishes {t : SpecOf (Bin K)} (h : t ∈ (Hypersurface.principal f).support) :
    f ∈ t.asIdeal := by
  by_contra p
  have b : t ∈ (Hypersurface.principal f).support.compl := by
    rw [Saturation.open_spec]
    exact p
  exact b h

theorem zero_at {i : Patch} {x : SpecOf (Bin K)} {n : ℕ}
    (h : inclusion K (axis i) x ∈ (FiberEquation.member n f).support)
    (l : x.asIdeal ≤ (atCoord z).asIdeal) :
    eval (vector z i) (ValuedArc.form n f) = 0 := by
  have t := pull_support _ _ h
  rw [FiberEquation.member,Hypersurface.restrict,Hypersurface.localIdeal,MovingForm.same_read] at t
  rw [← CenterMeet.dehom_value]
  exact (atCoord_mem _ _).mp (l (vanishes t))

theorem image_eq {i : Patch} {y : Fin 2 → K}
    (h : vector y i 0 ≠ 0 ∧ vector y i = vector y i 0 • planePoint (z 0,z 1)) :
    markedPoint z (fieldPoint K) = inclusion K (axis i) (atCoord y) := by
  have t : MarkedPoint (fun _ : Ten => (z 0,z 1)) (vector y i) := ⟨0,h⟩
  obtain ⟨k,e⟩ := SmoothFiber.mark_map t
  change markedPoint (markCoordinate (z 0,z 1)) = _ at e
  rw [mark_pair] at e
  exact congrArg (fun f : SpecOf K ⟶ ProjectiveMarks.Plane K => f (fieldPoint K)) e

end
end EPI.Incidence.Coble.Crossing
