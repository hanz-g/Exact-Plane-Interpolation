import EPIPaperIConeRestriction
import EPIPaperIQuadraticDirections

/-! Intersect a global strict transform with a chosen exceptional component by taking the initial form. The formula includes the scheme structure. -/
namespace EPI.Incidence.Coble.MarkLine
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing
variable {U : Ten → Fin 2 → K} {j : Ten}
variable (d : Separated U) (L : ProjectiveMarks.Window U j) (i : Fin 2)

open EPI.Incidence.Coble.ProjCoordinates (single single_X)
open EPI.Incidence.Coble.LineScheme (pull opposite)

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom pivot free)
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Torsion
open EPI.PolynomialJet EPI.Leading
open EPI.Incidence.Coble.Hypersurface (principal)
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Saturation EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.FiberEquation

abbrev directionMap (d : Separated U) (N : Neighborhoods U) (j : Ten) :=
  (projective d N j).hom ≫ incl U j

theorem initial_form [Infinite K] {w : Ten → K × K}
    {D : (ProjectiveMarks.Plane K).IdealSheafData} {m : ℕ} {F : Bin K}
    (d : Separated (coordsOf w)) (N : Neighborhoods (coordsOf w)) (j : Ten)
    (p : D.comap (ProjectiveMarks.front K) = Hypersurface.principal F)
    (r : ExactOrder (w j) F m) :
    (StrictCurve.transform (coordsOf w) D).comap (directionMap d N j) =
      Hypersurface.ideal (show (top m (shift (w j) F)).IsHomogeneous m from
        homogeneousComponent_isHomogeneous _ _) := by
  apply Hypersurface.unique
  intro i
  have h : ReesChange.radial (coordsOf w j) i F = X 0 ^ m * strict (w j) i m F :=
    (TotalFormula.radial_field _ _ _).trans (strict_factor i r.1)
  have g := StrictCurve.on_entry d (N j) i p h (prime_cancel prime_X (primitive r i))
  rw [← comap_comp,directionMap,← Category.assoc,proj_patch,patch_incl,comap_comp,g,
    ← comap_comp,inside_within,zeroLine,Hypersurface.pull,cone_formula i r.1]
  rfl

variable [CharZero K] [IsAlgClosed K]

theorem center_two (V : Cover T s) (d : Separated (specialList e))
    (N : Neighborhoods (specialList e)) (j : Ten) :
    (FiberEquation.center V).comap (directionMap d N j) =
      linear (NormalBase.tangent (Marked.point e) j false) *
        linear (NormalBase.tangent (Marked.point e) j true) := by
  have r : ExactOrder (site (Marked.point e) j) (affine V.equation) 2 :=
    (affine_sextic e V.sextic).1.order j
  exact (initial_form (w:=site (Marked.point e)) d N j (read V.sextic.degree) r).trans
    (split _ r.initial (on_cone V.sextic j false) (on_cone V.sextic j true) (tangent_det e j))

end
end EPI.Incidence.Coble.MarkLine
