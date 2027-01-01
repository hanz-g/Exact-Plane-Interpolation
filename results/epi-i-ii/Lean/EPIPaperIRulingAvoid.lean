import EPIPaperIRulingGlobal

/-! The unmarked part of the original surface satisfies the fast and slow frame conditions. -/
namespace EPI.Incidence.Coble.RulingPoint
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

open EPI.Incidence.Coble.SeamAffine
variable {Y : Scheme.{u}} {F : Expansion K 11} {E : Expansion K 1}
variable {p : Y ⟶ BlowCenter.Surface W} {q : Y ⟶ SpecOf (Polys (PowerSeries K))}


open EPI.Incidence.Coble.ModifiedCentre (Presentation swiftStrict gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal swiftBridge gentleBridge)
open EPI.Incidence.Coble.SplitSections (excluded omitted)
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem chart_special (i : PlaneOverlap.Patch) (z : Fin 2 → K) :
    ModifiedCentre.chart K i (chartPoint z) =
      planeMap PowerSeries.constantCoeff
        (ProjCoordinates.inclusion K (PlaneOverlap.axis i) (JacobianOpen.atCoord z)) := by
  change _ = (ProjCoordinates.inclusion K (PlaneOverlap.axis i) ≫
    PlaneBase.project (PowerSeries.constantCoeff (R:=K)) 2) (JacobianOpen.atCoord z)
  rw [PlaneBase.chart,Scheme.Hom.comp_apply]
  rfl

omit [IsAlgClosed K] in
theorem avoids_marks (d : Separated W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    {i : PlaneOverlap.Patch} {z : Fin 2 → K}
    (l : ModifiedCentre.chart K i (chartPoint z) ∈ outside W) : ¬ excluded e i z := by
  intro b
  have m := SmoothFiber.in_center (v:=site (point e)) (i:=i) (z:=z) h.apart
    (SmoothFiber.as_mark (CenterMeet.chart_not_zero _ _) b)
  change ProjCoordinates.inclusion K (PlaneOverlap.axis i) (JacobianOpen.atCoord z) ∈
    (centre (specialList e)).support at m
  rw [← h.marks,BlowBase.center _ d,support_comap] at m
  rw [chart_special] at l
  exact l m

theorem from_actual (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (m : Presentation V t p q F E) :
    Coupled p q (alphaActualSecondCenter V t) t.ker (fastIdeal V W) (slowIdeal V W)
      (oldIdeal a h) F E := by
  have : Flat (BlowCenter.family W) := RadialChart.flat_surface (ProjectiveMarks.lifted a.family.changes)
  exact ⟨⟨m.left,m.right,m.both.fast,m.centre,ModifiedCentre.parameter h p q m.time,
    alpha_actual_second_total_coefficient_ideal_product a h⟩,m.fast,m.slow,m.both.slow,m.both.same⟩

end
end EPI.Incidence.Coble.RulingPoint
