import EPIPaperISeamCoordinates

/-! For every representative of a node, the labelled point lies at the specified affine coordinates on the actual original surface. -/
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

omit [CharZero K] [IsAlgClosed K] in
def Presents (p : SpecOf K ⟶ BlowBase.central e) : SpecialNode.Window K → Prop
  | .plane (.back z) => p ≫ down (specialList e) = atMark z ≫ inclusion K (2 : Fin 3)
  | .old r i z => OnRay d p (indexOf r) i z
  | .first i z => OnRay d p 0 i z
  | _ => False

theorem fast_place {α : Marked.Label} {P : Location K} (l : Reads e α P) :
    Presents d (fast V d α ≫ (center V).subschemeι) (SpecialNode.fromFast P) := by
  cases P with
  | plane z =>
    obtain ⟨k,rfl,rfl⟩ := l
    rw [plane_label,plane,(line_sections V d).choose_spec.1]
    change (_ ≫ _) ≫ down _ = _
    rw [Category.assoc,StrictLine.lifted_down,StrictLine.contact,MarkLine.rationalAt,
      Category.assoc,StrictLine.coordinate_chart,← Category.assoc,read_line]
    rfl
  | above r i z =>
    obtain ⟨b,rfl,u⟩ := l
    rw [older_label,older,(old_sections V d r).choose_spec.1,tangent_chart _ u]
    exact on_ray d (indexOf r) i u.1

theorem fast_window (p : SpecialNode.Singular e (SpecialNode.fast V)) :
    Presents d (fast V d (SpecialNode.fastLabel V (Quotient.mk _ p)) ≫ (center V).subschemeι) p.val := by
  obtain ⟨P,rfl⟩ := SpecialNode.fast_surj V p
  rw [SpecialNode.fast_representative]
  exact fast_place V d (read_spec P)

theorem slow_window (p : SpecialNode.Singular e (SpecialNode.slow V)) :
    Presents d (slow V d (SpecialNode.slowLabel V (Quotient.mk _ p)) ≫ (center V).subschemeι) p.val := by
  obtain ⟨i,z,w,u,_⟩ := SpecialNode.slow_ends V p
  rw [w,slow,(first_sections V d).choose_spec.1,tangent_chart _ u]
  exact on_ray d 0 i u.1

end
end EPI.Incidence.Coble.OldNodes
