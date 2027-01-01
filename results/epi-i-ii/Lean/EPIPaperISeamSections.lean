import EPIPaperICutSections

/-! Transport each labelled intersection onto the central sextic without changing the map to the marked surface. -/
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

abbrev ground (V : Cover T s) := (center V).subschemeι ≫ BlowCenter.family (specialList e)
abbrev exceptional (d : Separated (specialList e)) (j : Ten) := directionMap d (chooseAll d) j

omit [CharZero K] [IsAlgClosed K] in
theorem exc_ker (j : Ten) :
    (exceptional d j).ker = ExceptionalWeight.point (specialList e) j := by
  rw [exceptional,directionMap,Scheme.Hom.ker_comp_of_isIso,MarkLine.incl,ker_subschemeι]

omit [CharZero K] [IsAlgClosed K] in
theorem exc_base (j : Ten) :
    exceptional d j ≫ BlowCenter.family (specialList e) = ProjCoordinates.ground K 1 := by
  rw [exceptional,directionMap,Category.assoc,MarkLine.ground]

instance exc_closed (d : Separated (specialList e)) (j : Ten) :
    IsClosedImmersion (exceptional d j) := by unfold exceptional directionMap;infer_instance

theorem line_sections :
    ∃ p : Fin 4 → (SpecOf K ⟶ (center V).subscheme),
      (∀ k, p k ≫ (center V).subschemeι = StrictLine.contact e k ≫ StrictLine.lifted d) ∧
      Cut (ground V) ((oldLine e).comap (center V).subschemeι) p := by
  have c := boundary_cut e
  rw [← StrictLine.strict_four V d] at c
  rw [← StrictLine.lifted_kernel d]
  exact Cut.switch_sub _ _ (StrictLine.lifted_ground d) c

theorem old_sections (r : Fin 9) :
    ∃ p : Bool → (SpecOf K ⟶ (center V).subscheme),
      (∀ b, p b ≫ (center V).subschemeι =
        tangentPoint (old_separated e r) b ≫ exceptional d (indexOf r)) ∧
      Cut (ground V) ((ExceptionalWeight.point (specialList e) (indexOf r)).comap
        (center V).subschemeι) p := by
  have c := tangent_cut (old_separated e r)
  rw [← swift d V r] at c
  rw [← exc_ker d]
  exact Cut.switch_sub _ _ (exc_base d _) c

theorem first_sections :
    ∃ p : Bool → (SpecOf K ⟶ (center V).subscheme),
      (∀ b, p b ≫ (center V).subschemeι =
        tangentPoint (SlowContacts.separated (opens e)) b ≫ exceptional d 0) ∧
      Cut (ground V) ((ExceptionalWeight.point (specialList e) 0).comap
        (center V).subschemeι) p := by
  have c := tangent_cut (SlowContacts.separated (opens e))
  rw [← gentle d V] at c
  rw [← exc_ker d]
  exact Cut.switch_sub _ _ (exc_base d _) c

end
end EPI.Incidence.Coble.OldNodes
