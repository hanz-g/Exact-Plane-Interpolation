import EPIPaperILabelTransport

/-! The two points determined by a pair of tangent directions are independent of the affine charts in which those directions are read. -/
namespace EPI.Incidence.Coble.OldNodes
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

open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.Torsion EPI.Leading EPI.PolynomialJet
open EPI.Incidence.Coble.FiberEquation (center)
open EPI.Incidence.Coble.MarkLine (directionMap linear)

variable {u : Bool → Fin 2 → K}
variable (a : wedge (u false) (u true) ≠ 0)

def tangentPoint (b : Bool) : SpecOf K ⟶ space K 1 :=
  (MarkLine.reduced (vector_nonzero a b)).choose

theorem tangent_ideal (b : Bool) : (tangentPoint a b).ker = linear (u b) :=
  (MarkLine.reduced (vector_nonzero a b)).choose_spec.2.2.symm

theorem tangent_cut :
    Cut (ProjCoordinates.ground K 1) (linear (u false) * linear (u true)) (tangentPoint a) := by
  refine ⟨fun b => (MarkLine.reduced (vector_nonzero a b)).choose_spec.1,
    fun b => (MarkLine.reduced (vector_nonzero a b)).choose_spec.2.1,?_,?_⟩
  · intro i j n
    rw [tangent_ideal,tangent_ideal]
    cases i <;> cases j
    · exact (n rfl).elim
    · exact MarkLine.apart a
    · rw [sup_comm];exact MarkLine.apart a
    exact (n rfl).elim
  rw [Fintype.prod_bool,tangent_ideal,tangent_ideal,mul_comm]

theorem tangent_chart {b : Bool} {i : Fin 2} {z : Fin 2 → K} (r : Represents (u b) i z) :
    tangentPoint a b = MarkLine.rationalAt i (z 1) :=
  section_eq ((tangent_cut a).ground b) (MarkLine.rational_base i _)
    ((tangent_ideal a b).trans (MarkLine.represented i r))

theorem boundary_cut (e : FieldOfDefinition →+* K) :
    Cut (ProjCoordinates.ground K 1) (StrictLine.four e) (StrictLine.contact e) := by
  refine ⟨fun _ => MarkLine.rational_closed _ _,fun _ => MarkLine.rational_base _ _,
    StrictLine.separate e,?_⟩
  rw [StrictLine.four_product]
  exact Finset.prod_congr rfl (fun i _ => StrictLine.contact_ideal e i)

end
end EPI.Incidence.Coble.OldNodes
