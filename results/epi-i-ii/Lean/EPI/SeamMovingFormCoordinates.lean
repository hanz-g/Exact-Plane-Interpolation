import EPI.SeamHypersurfaceResult

/-! The uniform Proj coordinates coincide with the three ordered coordinates of the moving forms. -/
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
theorem omitted (i : Patch) (r : Fin 2) :
    PlaneOverlap.free i r = (axis i).succAbove r := by
  cases i <;> fin_cases r <;> rfl

theorem same_coords (i : Patch) (j : Fin 3) :
    ProjCoordinates.coords R (axis i) j = PlaneOverlap.coordinate i j := by
  rcases PlaneOverlap.exhaustive i j with rfl|⟨k,rfl⟩
  · rw [ProjCoordinates.pivot,coord_axis]
  rw [coord_free,omitted,ProjCoordinates.free]

theorem same_read (F : MvPolynomial (Fin 3) R) (i : Patch) :
    equation F (axis i) = PlaneOverlap.dehom R i F := by
  unfold equation ProjCoordinates.dehom
  rw [show ProjCoordinates.coords R (axis i) = PlaneOverlap.coordinate i
      from funext (same_coords i)]
  rfl

end
end EPI.Incidence.Coble.MovingForm
