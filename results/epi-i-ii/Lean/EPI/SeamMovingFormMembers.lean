import EPI.SeamMovingFormCoordinates

/-! Integral families of ideals in the actual projective plane and their geometric generic forms. -/
namespace EPI.Incidence.Coble.MovingForm
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Hypersurface
open EPIOneMarkedRees EPI.PolynomialJet Image
variable {K : Type u} [Field K] {R : Type u} [CommRing R]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
theorem fast_degree (V : Cover Y s) : (fastLift V).IsHomogeneous 67 := ValuedArc.form_degree ..
theorem slow_degree (V : Cover Y s) : (slowLift V).IsHomogeneous 6 := ValuedArc.form_degree ..

def fast (V : Cover Y s) : (ProjectiveMarks.Plane (PowerSeries K)).IdealSheafData :=
  Hypersurface.ideal (fast_degree V)
def slow (V : Cover Y s) : (ProjectiveMarks.Plane (PowerSeries K)).IdealSheafData :=
  Hypersurface.ideal (slow_degree V)

theorem fast_read (V : Cover Y s) (a : q.totalDegree ≤ 67) (i : Patch) :
    (fast V).comap (ProjCoordinates.inclusion _ (axis i)) = principal (whole (swift V i)) := by
  rw [fast,Hypersurface.restrict,Hypersurface.localIdeal,same_read,integral_fast V a i]

theorem slow_read (V : Cover Y s) (a : s.totalDegree ≤ 6) (i : Patch) :
    (slow V).comap (ProjCoordinates.inclusion _ (axis i)) = principal (whole (gentle V i)) := by
  rw [slow,Hypersurface.restrict,Hypersurface.localIdeal,same_read,integral_slow V a i]

theorem fast_generic (V : Cover Y s) :
    MvPolynomial.map (genericMap K) (fastLift V) = ValuedArc.form 67 q := by
  rw [fastLift,form_map]
  exact congrArg (ValuedArc.form 67) V.more.main.2.2

theorem slow_generic (V : Cover Y s) :
    MvPolynomial.map (genericMap K) (slowLift V) = ValuedArc.form 6 s := by
  rw [slowLift,form_map]
  exact congrArg (ValuedArc.form 6) V.more.mainSlow.member

end
end EPI.Incidence.Coble.MovingForm
