import EPIPaperIModifiedLine
import TauCeti.AlgebraicGeometry.IdealSheaf.Product

/-! The old part of the fast special fibre is the scheme-theoretic union of ten pairwise disjoint marked divisors. The ideal of the slow part is the first exceptional summand alone. -/
namespace EPI.Incidence.Coble.ModifiedCentre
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
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.RadialChart hiding principal
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Smoothing

open EPI.Incidence.Coble.ModifiedChart EPI.Incidence.Coble.SeamAffine
variable {Y : Scheme.{u}} {F : Expansion K 11} {E : Expansion K 1}
variable {p : Y ⟶ BlowCenter.Surface W} {q : Y ⟶ SpecOf (Polys (PowerSeries K))}

def branch (e : FieldOfDefinition →+* K) (j : Ten) :=
  if j = 0 then oldLine e else ExceptionalWeight.point (specialList e) j

theorem product_branches (e : FieldOfDefinition →+* K) :
    ∏ j, branch e j = oldLine e * remaining e := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Ten)),FiberEquation.remaining]
  rw [show branch e 0 = oldLine e from rfl]
  refine congrArg (oldLine e * ·) (Finset.prod_congr rfl ?_)
  intro j h
  simp [branch,(Finset.mem_erase.mp h).1]

variable [CharZero K]

theorem disjoint_branches (d : Separated (specialList e)) :
    _root_.Pairwise (fun i j => Disjoint (branch e i).support (branch e j).support) := by
  intro i j n
  rw [← sup_eq_top_iff_disjoint_support]
  by_cases a : i = 0
  · subst i
    simpa only [branch,ite_true,ite_eq_right n.symm] using line_separate d j n.symm
  by_cases b : j = 0
  · subst j
    rw [sup_comm]
    simpa only [branch,ite_true,ite_eq_right a] using line_separate d i a
  simpa only [branch,ite_eq_right a,ite_eq_right b] using disjoint_points d n

theorem Old.decompose [IsAlgClosed K] {a : FiberEquation.Complete V W}
    {h : Over W PowerSeries.constantCoeff (specialList e) t} (w : Old a h) :
    (swiftStrict V t).comap (alphaActualSecondOldLift a h) = ⨅ j, branch e j := by
  rw [w.1,← product_branches]
  have l : (↑(Finset.univ : Finset Ten) : Set Ten).Pairwise
      (fun i j => Disjoint (branch e i).support (branch e j).support) :=
    fun _ _ _ _ n => disjoint_branches h.apart n
  simpa only [Finset.mem_univ,iInf_pos] using
    prod_eq_iInf_of_pairwise_disjoint_support (I:=branch e) l

end
end EPI.Incidence.Coble.ModifiedCentre
