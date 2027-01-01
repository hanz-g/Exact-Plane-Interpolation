import EPI.SeamCrossingSupports

/-! Choosing an algebraic specialization inside a prescribed open excludes even non-closed extra intersections. -/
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
theorem closed_range {X Y : Scheme.{u}} (j : Y ⟶ X) [IsClosedImmersion j] :
    (j.ker.support : Set X) = Set.range j := by
  rw [Scheme.Hom.support_ker,j.isClosedEmbedding.isClosed_range.closure_eq]

variable [IsAlgClosed K]
variable (d : Separated (coordsOf v)) (p : Actual v a f) (q : Actual v b g)
variable (h : Single v a b f g z)
include d p q h

theorem only_plane {x : ProjectiveMarks.Plane K} (o : x ∈ outside (coordsOf v))
    (t : x ∈ (Together a b f g).support) : x ∈ Set.range (markedPoint z) := by
  by_contra e
  have b : x ∈ (markedPoint z).ker.support.compl := by
    change x ∉ ((markedPoint z).ker.support : Set (ProjectiveMarks.Plane K))
    rwa [closed_range]
  obtain ⟨k,y,rfl⟩ := covered x
  obtain ⟨i,rfl⟩ := RelativeCurve.axis_surjective k
  let U : (ProjectiveMarks.Plane K).Opens :=
    outside (coordsOf v) ⊓ (markedPoint z).ker.support.compl
  obtain ⟨w,l,m⟩ := in_open (inclusion K (axis i) ⁻¹ᵁ U) (x:=y) ⟨o,b⟩
  have n : ¬ MarkedPoint v (vector w i) := fun r => m.1 (SmoothFiber.in_center d r)
  rw [Together,support_sup] at t
  have r := projective p q h (CenterMeet.chart_not_zero i w) n (zero_at t.1 l) (zero_at t.2 l)
  exact m.2 ((markedPoint z).range_subset_ker_support ⟨_,image_eq r⟩)

end
end EPI.Incidence.Coble.Crossing
