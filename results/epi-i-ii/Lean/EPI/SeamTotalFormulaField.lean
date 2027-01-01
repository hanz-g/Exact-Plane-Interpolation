import EPI.SeamExceptionalWeightResult

/-! The ideal identity for the total transform over a field follows from the ten exact orders. -/
namespace EPI.Incidence.Coble.TotalFormula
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
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
variable {v : Ten → K × K} {F : Bin K} {n : Ten → ℕ}

theorem radial_field (p : K × K) (i : Fin 2) (F : Bin K) :
    radial (markCoordinate p) i F = blow p i F := by
  simpa only [MvPolynomial.map_id,RingHom.id_apply,RingHom.id_comp] using
    ReesChange.radial_field (RingHom.id K) (w:=markCoordinate p) (p:=p) rfl i F

theorem polynomial [Infinite K] (h : ∀ j, ExactOrder (v j) F (n j)) :
    ExceptionalWeight.Exact (coordsOf v) n F := by
  intro j i
  refine ⟨strict (v j) i (n j) F,?_,prime_cancel prime_X (primitive (h j) i)⟩
  exact (radial_field _ _ _).trans (strict_factor i (h j).1)

theorem over_field [Infinite K] (d : Separated (coordsOf v)) {B : (ProjectiveMarks.Plane K).IdealSheafData}
    (f : B.comap (front K) = principal F) (h : ∀ j, ExactOrder (v j) F (n j)) :
    B.comap (down (coordsOf v)) =
      ExceptionalWeight.weight (coordsOf v) n * StrictCurve.transform (coordsOf v) B :=
  total_factor d f (polynomial h)

end
end EPI.Incidence.Coble.TotalFormula
