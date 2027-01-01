import EPIPaperIRulingRadius

/-! Admissible simultaneous windows over every point of the actual moving ten-point blowup. -/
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

abbrev LocatedAt (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  Available e (BlowCenter.family W) (alphaActualSecondCenter V t) t.ker
    (fastIdeal V W) (slowIdeal V W) (oldIdeal a h)

theorem locate_pair (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    {x : BlowCenter.Surface W} (l : x ∈ Set.range p) (c : Presentation V t p q F E)
    {bad : (Fin 2 → K) → Prop} (b : SplitSections.Basis e F E bad)
    (m : ∀ (y : Y) (z : Fin 2 → K), p y = x → q y = chartPoint z → ¬ bad z) :
    LocatedAt a h x :=
  ⟨_,_,_,_,_,_,l,c.time,from_actual a h c,b,m⟩

theorem available (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (b : LabelFrame.Atlas V) (x : BlowCenter.Surface W) : LocatedAt a h x := by
  have d := ProjectiveMarks.lifted a.family.changes
  have g := SplitSections.bases b a.family.changes
  by_cases u : x ∈ Set.range (plain W)
  · obtain ⟨y,rfl⟩ := u
    obtain ⟨i,l⟩ := ModifiedCentre.chart_cover ((outside W).ι y)
    let p := pullback.fst (outside W).ι (ModifiedCentre.chart K i)
    let q := pullback.snd (outside W).ι (ModifiedCentre.chart K i)
    have k : y ∈ Set.range p := by
      rw [show Set.range p = _ from Scheme.Pullback.range_fst _ _]
      exact l
    obtain ⟨z,rfl⟩ := k
    apply locate_pair a h ⟨z,rfl⟩ (ModifiedCentre.ordinary a h d p q i pullback.condition) (g.plane i)
    intro r v _ m
    apply avoids_marks d h
    rw [← m]
    change (q ≫ ModifiedCentre.chart K i) r ∈ _
    rw [show q ≫ _ = p ≫ (outside W).ι from pullback.condition.symm]
    exact (p r).property
  obtain ⟨j,i,l⟩ := (RadialChart.covering d (chooseAll d) x).resolve_left u
  rcases cases_index j with rfl|⟨r,rfl⟩
  · exact locate_pair a h l (ModifiedCentre.initial a h d _ _) (g.first i)
      (fun y z o n m => m.1 (radius_zero d _ i y z (o.symm ▸ u) n))
  exact locate_pair a h l (ModifiedCentre.former a h d r _ _) (g.old r i)
    (fun y z o n m => m.1 (radius_zero d _ i y z (o.symm ▸ u) n))

end
end EPI.Incidence.Coble.RulingPoint
