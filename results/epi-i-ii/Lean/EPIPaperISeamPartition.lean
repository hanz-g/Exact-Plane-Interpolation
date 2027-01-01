import EPIPaperIRowsOfPoints

/-! Regroup the ten pairwise disjoint old components as the line and nine rows of two, with the very labels entering the loop cycles. -/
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

abbrev Index := Fin 4 ⊕ Fin 9 × Bool
def code : Index → Marked.Label
  | .inl k => k.castAdd 18
  | .inr a => Image.label a

def order : Index ≃ Marked.Label :=
  Equiv.ofBijective code ((Fintype.bijective_iff_injective_and_card code).mpr
    ⟨fun i j n => (show ∀ a b, code a = code b → a = b by decide +kernel) i j n,by decide⟩)

def position : Option (Fin 9) ≃ Ten := (Equiv.ofBijective ordered reordered).symm

theorem at_first : position none = 0 := reordered.injective (position.symm_apply_apply none)

theorem at_later (r : Fin 9) : position (some r) = indexOf r := rfl

def factor (V : Cover T s) (j : Ten) :=
  (ModifiedCentre.branch e j).comap (center V).subschemeι

omit [CharZero K] [IsAlgClosed K] in
theorem line_factor : factor V 0 = (oldLine e).comap (center V).subschemeι := rfl

omit [CharZero K] [IsAlgClosed K] in
theorem pair_factor (r : Fin 9) : factor V (indexOf r) =
    (ExceptionalWeight.point (specialList e) (indexOf r)).comap (center V).subschemeι := by
  rw [factor,ModifiedCentre.branch,ite_eq_right (index_ne r)]

omit [CharZero K] [IsAlgClosed K] in
theorem grouped : ∏ j, factor V j = factor V 0 * ∏ r, factor V (indexOf r) := by
  rw [← position.prod_comp,Fintype.prod_option,at_first]
  rfl

omit [IsAlgClosed K] in
include d in
theorem apart : _root_.Pairwise (fun i j => factor V i ⊔ factor V j = ⊤) := by
  intro i j n
  rw [factor,factor,← comap_sup,sup_eq_top_iff_disjoint_support.mpr
    (ModifiedCentre.disjoint_branches d n),comap_top]

end
end EPI.Incidence.Coble.OldNodes
