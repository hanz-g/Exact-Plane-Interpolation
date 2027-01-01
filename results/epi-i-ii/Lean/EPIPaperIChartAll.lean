import EPIPaperIChartWindows
import EPI.SeamParameterMembers

/-! The windows used in the local deformation and normalization computations cover the whole ten-point surface. The resulting strict transforms are the two schemes computed on every window. -/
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

def At (V : Cover T s) (t : central e ⟶ BlowCenter.Surface W) (x : BlowCenter.Surface W) :=
  ∃ (Y : Scheme.{u}) (p : Y ⟶ BlowCenter.Surface W) (q : Y ⟶ SpecOf (Polys (PowerSeries K)))
    (F : Expansion K 11) (E : Expansion K 1), x ∈ Set.range p ∧
      (∃ j, ParameterOpen.Member V j F E) ∧ Presentation V t p q F E ∧
      Realized (alphaActualSecondCenter V t) (fastIdeal V W) F p q ∧
      Realized (alphaActualSecondCenter V t) (slowIdeal V W) E p q

theorem at_of {x : BlowCenter.Surface W} (h : x ∈ Set.range p)
    (b : Presentation V t p q F E) {j} (c : ParameterOpen.Member V j F E) :
    At V t x := ⟨_,_,_,_,_,h,⟨_,c⟩,b,b.realized⟩

theorem chart_cover (x : ProjectiveMarks.Plane (PowerSeries K)) :
    ∃ i, x ∈ Set.range (chart K i) := by
  obtain ⟨i,y,rfl⟩ := ProjCoordinates.covered x
  fin_cases i
  · exact ⟨.front,y,rfl⟩
  · exact ⟨.middle,y,rfl⟩
  exact ⟨.last,y,rfl⟩

theorem atlas [CharZero K] [IsAlgClosed K] (a : FiberEquation.Complete V W)
    (h : Over W PowerSeries.constantCoeff (specialList e) t) (x : BlowCenter.Surface W) :
    At V t x := by
  have d := ProjectiveMarks.lifted a.family.changes
  rcases RadialChart.covering d (chooseAll d) x with u|⟨j,i,u⟩
  · obtain ⟨y,rfl⟩ := u
    obtain ⟨i,l⟩ := chart_cover ((outside W).ι y)
    have k : y ∈ Set.range (pullback.fst (outside W).ι (chart K i)) := by
      rw [Scheme.Pullback.range_fst]
      exact l
    obtain ⟨z,rfl⟩ := k
    exact at_of ⟨z,rfl⟩ (ordinary a h d (pullback.fst (outside W).ι (chart K i))
      (pullback.snd _ _) i pullback.condition) (.plain i)
  rcases cases_index j with rfl|⟨r,rfl⟩
  · exact at_of u (initial a h d _ _) (.first i)
  exact at_of u (former a h d r _ _) (.old r i)

end
end EPI.Incidence.Coble.ModifiedCentre
