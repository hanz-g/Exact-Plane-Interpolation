import EPI.SeamTotalFormulaResult

/-! The actual strict ideal of a homogenized field equation on a marked plane. -/
namespace EPI.Incidence.Coble.FiberEquation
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
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.TotalFormula
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
variable {n : ℕ} {F : H 3 K}

theorem read (p : F.IsHomogeneous n) :
    (Hypersurface.ideal p).comap (ProjectiveMarks.front K) = principal (affine F) := by
  change (Hypersurface.ideal p).comap (inclusion K (PlaneOverlap.axis .front)) = _
  rw [Hypersurface.restrict,Hypersurface.localIdeal,MovingForm.same_read,PlaneOverlap.front]

def member (n : ℕ) (q : Bin K) : (ProjectiveMarks.Plane K).IdealSheafData :=
  Hypersurface.ideal (ValuedArc.form_degree n q)

theorem affine_member {q : Bin K} (l : q.totalDegree ≤ n) :
    (member n q).comap (ProjectiveMarks.front K) = principal q := by
  rw [member,read,ValuedArc.affine_form l]

def curve (v : Ten → K × K) (n : ℕ) (q : Bin K) : (general v).IdealSheafData :=
  StrictCurve.transform (coordsOf v) (member n q)

theorem field_curve [Infinite K] {v : Ten → K × K} {q : Bin K} {m : Ten → ℕ}
    (d : Separated (coordsOf v)) (l : q.totalDegree ≤ n) (o : ∀ j, ExactOrder (v j) q (m j)) :
    (member n q).comap (down (coordsOf v)) =
      ExceptionalWeight.weight (coordsOf v) m * curve v n q :=
  over_field d (affine_member l) o

end
end EPI.Incidence.Coble.FiberEquation
