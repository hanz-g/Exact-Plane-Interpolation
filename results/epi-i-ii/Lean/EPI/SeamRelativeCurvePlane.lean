import EPI.SeamRelativeCurvePair

/-! The moving curves are relative divisors in the plane and on the unmodified part of the blowup. -/
namespace EPI.Incidence.Coble.RelativeCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.MovingForm
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.PlaneOverlap
open EPIOneMarkedRees EPI.PolynomialJet Image

variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
theorem axis_surjective (k : Fin 3) : ∃ i : Patch, axis i = k := by
  fin_cases k
  · exact ⟨.front,rfl⟩
  · exact ⟨.middle,rfl⟩
  exact ⟨.last,rfl⟩

theorem in_plane (a : MovingForm.Equations V) (b : SeamAffine.GlobalCharts V) :
    Both (MovingForm.fast V) (MovingForm.slow V) (base (PowerSeries K)) := by
  apply local_pair
  intro x
  obtain ⟨k,t⟩ := ProjCoordinates.covered x
  obtain ⟨i,rfl⟩ := axis_surjective k
  refine ⟨_,ProjCoordinates.inclusion _ (axis i),inferInstance,t,?_⟩
  rw [a.fast_local,a.slow_local,ProjectiveMarks.base,ProjCoordinates.inclusion_base]
  exact two (b.plane i)

theorem plain_relative (a : StrictCurve.Global V W) (b : SeamAffine.GlobalCharts V) :
    Both ((StrictCurve.transform W (MovingForm.fast V)).comap (plain W))
      ((StrictCurve.transform W (MovingForm.slow V)).comap (plain W)) (plain W ≫ family W) := by
  rw [a.fast_outside,a.slow_outside,BlowCenter.family,← Category.assoc,plain_down]
  exact (in_plane a.equations b).pull _

end
end EPI.Incidence.Coble.RelativeCurve
