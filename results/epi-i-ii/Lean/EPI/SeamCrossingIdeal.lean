import EPI.SeamCrossingAxes

/-! Scheme-theoretic transverse intersection on the whole ten-point blow-up, including both charts over every mark. -/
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
theorem section_plain (d : Separated (coordsOf v)) (h : Single v a b f g z) :
    (sectionAt d h).ker.comap (plain (coordsOf v)) =
      (markedPoint z).ker.comap (outside (coordsOf v)).ι := by
  have : IsClosedImmersion (inside d h ≫ plain (coordsOf v)) := section_closed d h
  have : IsClosedImmersion (inside d h ≫ (outside (coordsOf v)).ι) := by
    rw [inside_plane]
    infer_instance
  rw [sectionAt,pull_kernel,← inside_plane d h,pull_kernel]

variable [IsAlgClosed K]
variable (d : Separated (coordsOf v)) (p : Actual v a f) (q : Actual v b g)
variable (h : Single v a b f g z)
include d p q h

theorem ideal_eq :
    intersection v a b f g = (sectionAt d h).ker := by
  apply equal_locally
  intro x
  by_cases o : x ∈ Set.range (plain (coordsOf v))
  · obtain ⟨y,rfl⟩ := o
    apply (Crossing.restrict _ _ (plain _) y).mpr
    rw [section_plain,intersection,comap_sup,FiberEquation.curve,FiberEquation.curve,
      StrictCurve.on_plain,StrictCurve.on_plain,← comap_sup]
    apply (Crossing.restrict _ _ (outside _).ι y).mp
    by_cases m : (outside (coordsOf v)).ι y ∈ Set.range (markedPoint z)
    · obtain ⟨w,t⟩ := m
      rw [← t]
      exact at_plane p q h w
    apply outside_both
    · exact fun t => m (only_plane d p q h y.2 t)
    change _ ∉ ((markedPoint z).ker.support : Set (ProjectiveMarks.Plane K))
    rwa [closed_range]
  apply outside_both
  · obtain ⟨j,k,y,rfl⟩ := (covering d (chooseAll d) x).resolve_left o
    exact no_axis d p q h _ _ _ o
  change x ∉ ((sectionAt d h).ker.support : Set (general v))
  rw [closed_range]
  rintro ⟨y,rfl⟩
  exact o ⟨inside d h y,rfl⟩

end
end EPI.Incidence.Coble.Crossing
