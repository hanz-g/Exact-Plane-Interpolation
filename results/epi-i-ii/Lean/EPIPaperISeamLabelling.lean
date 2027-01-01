import EPIPaperISeamPartition

/-! All the old-side intersections on the actual seam, simultaneously, indexed by the fast and slow labels. -/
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

open EPI.Incidence.Coble.ModifiedCentre (branch)
variable (V : Cover T s)
variable [CharZero K] [IsAlgClosed K]
variable (d : Separated (specialList e))

def plane := (line_sections V d).choose
def older (r : Fin 9) := (old_sections V d r).choose
def slow := (first_sections V d).choose
def table := Sum.elim (plane V d) (Function.uncurry (older V d))
def fast := table V d ∘ order.symm

theorem plane_cut : Cut (ground V) (factor V 0) (plane V d) := (line_sections V d).choose_spec.2

theorem older_cut (r : Fin 9) : Cut (ground V) (factor V (indexOf r)) (older V d r) := by
  rw [pair_factor]
  exact (old_sections V d r).choose_spec.2

theorem fast_cut : Cut (ground V) (∏ j, factor V j) (fast V d) := by
  rw [grouped]
  have m : _root_.Pairwise (fun i j => factor V (indexOf i) ⊔ factor V (indexOf j) = ⊤) := by
    intro i j n
    exact apart V d (fun h => n (Option.some.inj
      ((ordered_index i).symm.trans ((congrArg ordered h).trans (ordered_index j)))))
  exact ((plane_cut V d).combine (Cut.rows (older_cut V d) m)
    (away_product (fun i => apart V d (index_ne i).symm))).renumber order.symm

theorem slow_cut : Cut (ground V)
    ((ExceptionalWeight.point (specialList e) 0).comap (center V).subschemeι) (slow V d) :=
  (first_sections V d).choose_spec.2

theorem plane_label (k : Fin 4) : fast V d (k.castAdd 18) = plane V d k := by
  change table V d (order.symm (order (.inl k))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem older_label (r : Fin 9) (b : Bool) :
    fast V d (Image.label (r,b)) = older V d r b := by
  change table V d (order.symm (order (.inr (r,b)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end
end EPI.Incidence.Coble.OldNodes
