import EPIPaperITraceOnLine

/-! The double contribution of the first mark cancels as a Cartier divisor, leaving the specified four points on the actual strict line. -/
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

open EPI.Incidence.Coble.FiberEquation

def four (e : FieldOfDefinition →+* K) :=
  Hypersurface.ideal (Image.residual_four (Marked.point e)).hom

theorem four_product (e : FieldOfDefinition →+* K) :
    four e = ∏ j, MarkLine.linear (boundary (Marked.point e) j) := by
  symm
  apply Hypersurface.unique
  intro i
  rw [comap_prod]
  simp only [MarkLine.linear,Hypersurface.restrict,Hypersurface.localIdeal,
    Hypersurface.equation,Image.residual,map_prod]
  let F := (fun j => ProjCoordinates.dehom K i (vanishAt (boundary (Marked.point e) j)))
  have h (A : Finset (Fin 4)) :
      (∏ j ∈ A, Hypersurface.principal (F j)) = Hypersurface.principal (∏ j ∈ A, F j) := by
    induction A using Finset.induction_on with
    | empty => rw [Finset.prod_empty,Finset.prod_empty,ModifiedCentre.unit_ideal isUnit_one,one_eq_top]
    | @insert a A n u => rw [Finset.prod_insert n,Finset.prod_insert n,u,ExceptionalWeight.product]
  exact h _

variable [CharZero K]

theorem trace_sextic (V : Cover T s) :
    (sextic V).comap (coordinate K) = (MarkLine.rationalAt 0 (0 : K)).ker ^ 2 * four e := by
  rw [FiberEquation.sextic,pull_trace,← marked_origin]
  obtain ⟨c,n,t⟩ := V.sextic.restriction (opens e) (point_solves e)
  symm
  apply Hypersurface.unique
  intro i
  rw [comap_mul,comap_pow,Hypersurface.restrict,four,Hypersurface.restrict]
  unfold Hypersurface.localIdeal Hypersurface.equation
  rw [t,map_mul,map_pow,map_mul,ExceptionalWeight.product,ExceptionalWeight.power]
  exact congrArg (_ * ·) (Hypersurface.same
    (((isUnit_iff_ne_zero.mpr n).map C).map (ProjCoordinates.dehom K i)) rfl)

theorem strict_four [IsAlgClosed K] (V : Cover T s) (d : Separated (specialList e)) :
    (FiberEquation.center V).comap (lifted d) = four e := by
  have b := congrArg (fun D => Scheme.IdealSheafData.comap D (lifted d)) (center_factor V d)
  rw [← comap_comp,lifted_down,trace_sextic,comap_mul,weights] at b
  exact (TauCeti.isEffectiveCartier_pow (point_cartier 0 (0 : K)) 2).mul_left_cancel b.symm

end
end EPI.Incidence.Coble.StrictLine
