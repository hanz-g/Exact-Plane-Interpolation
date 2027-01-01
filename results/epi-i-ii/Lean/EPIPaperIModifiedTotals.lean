import EPIPaperIChartAll
import EPIPaperIModifiedProduct

/-! Global equalities of ideal sheaves on the actual second blowup. The exceptional exponents are eleven and one. -/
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

variable [CharZero K] [IsAlgClosed K]
variable (a : FiberEquation.Complete V W)
    (h : Over W PowerSeries.constantCoeff (specialList e) t)

abbrev swiftStrict (V : Cover T s) (t : central e ⟶ BlowCenter.Surface W) :=
  ModifiedChart.residual (alphaActualSecondCenter V t) (fastIdeal V W)

abbrev gentleStrict (V : Cover T s) (t : central e ⟶ BlowCenter.Surface W) :=
  ModifiedChart.residual (alphaActualSecondCenter V t) (slowIdeal V W)

include a h in
theorem totals :
    (fastIdeal V W).comap (alphaActualSecondProjection V t) =
      alphaActualSecondExceptionalIdeal V t ^ 11 * swiftStrict V t ∧
    (slowIdeal V W).comap (alphaActualSecondProjection V t) =
      alphaActualSecondExceptionalIdeal V t * gentleStrict V t := by
  have := BlowCenter.noetherian W
  constructor
  · apply global_product K (alphaActualSecondCenter V t) (fastIdeal V W) 11
    intro x
    obtain ⟨Y,p,q,F,E,e,_,r,_⟩ := atlas a h x
    exact ⟨Y,p,q,F,e,r.left,r.right,r.both.fast,r.centre,r.fast⟩
  rw [← pow_one (alphaActualSecondExceptionalIdeal V t)]
  apply global_product K (alphaActualSecondCenter V t) (slowIdeal V W) 1
  intro x
  obtain ⟨Y,p,q,F,E,e,_,r,_⟩ := atlas a h x
  exact ⟨Y,p,q,E,e,r.left,r.right,r.both.slow,r.other,r.slow⟩

end
end EPI.Incidence.Coble.ModifiedCentre
