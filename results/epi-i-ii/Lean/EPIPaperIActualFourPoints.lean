import EPIPaperIActualResidualFour

/-! Four reduced points on the strict line with exactly the coordinates used in the fast node windows. -/
namespace EPI.Incidence.Coble.StrictLine
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image hiding pull
open EPIOneMarkedRees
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

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom)
open EPI.Incidence.Coble.LineScheme (pull opposite)
open EPI.Incidence.Coble.FiberEquation (oldLine)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.MarkLine (Points)
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

open EPI.Incidence.Coble.ProjCoordinates (single)
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve

open EPI.Incidence.Coble.FastContacts (lineSpot)

def contact (e : FieldOfDefinition →+* K) (a : Fin 4) :=
  MarkLine.rationalAt 1 (lineSpot (Marked.point e) a 0)

theorem contact_ideal (e : FieldOfDefinition →+* K) (a : Fin 4) :
    MarkLine.linear (boundary (Marked.point e) a) = (contact e a).ker :=
  MarkLine.section_ideal 1 ((opens e).line a)


theorem separate (e : FieldOfDefinition →+* K) :
    _root_.Pairwise (fun i j => (contact e i).ker ⊔ (contact e j).ker = ⊤) := by
  intro i j n
  rw [← contact_ideal,← contact_ideal]
  exact MarkLine.apart ((boundary_sep (opens e)).distinct i j n)

theorem points (e : FieldOfDefinition →+* K) :
    Points (ProjCoordinates.ground K 1) (four e) (Fin 4) := by
  refine ⟨contact e,fun i => ⟨MarkLine.rational_closed _ _,MarkLine.rational_base _ _⟩,separate e,?_⟩
  rw [← MarkLine.Points.product (separate e),four_product]
  exact Finset.prod_congr rfl (fun i _ => contact_ideal e i)

theorem four_on_surface [CharZero K] [IsAlgClosed K] (V : Cover T s) (d : Separated (specialList e)) :
    Points (BlowCenter.family (specialList e)) (FiberEquation.center V ⊔ oldLine e) (Fin 4) := by
  have r := points e
  rw [← strict_four V d] at r
  rw [← lifted_kernel d]
  exact r.cut _ _ (lifted_ground d)

end
end EPI.Incidence.Coble.StrictLine
