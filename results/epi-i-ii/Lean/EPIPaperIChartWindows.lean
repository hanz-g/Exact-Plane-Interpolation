import EPIPaperIChartPair

/-! The three projective and twenty radial windows on the marked family meet the simultaneous presentation criterion. -/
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
    (d : Separated W)
include a h

include d in
theorem ordinary (l : Y ⟶ (outside W).toScheme) [IsOpenImmersion l]
    (q : Y ⟶ SpecOf (Polys (PowerSeries K))) [IsOpenImmersion q] (i : Patch)
    (b : l ≫ (outside W).ι = q ≫ chart K i) :
    Presentation V t (l ≫ plain W) q (swift V i) (gentle V i) := by
  refine ⟨inferInstance,inferInstance,plain_family l q i b,a.family.chart.plane i,
    plane d h l q i b V,?_,?_⟩
  · rw [comap_comp,fastIdeal,a.family.fast_outside,← comap_comp,b,comap_comp,chart,
      a.family.equations.fast_local]
  rw [comap_comp,slowIdeal,a.family.slow_outside,← comap_comp,b,comap_comp,chart,
    a.family.equations.slow_local]

theorem initial (L : ProjectiveMarks.Window W 0) (i : Fin 2) :
    Presentation V t (entry d L i) (within L i) (T.first i) (V.slow.first i) := by
  obtain ⟨_,w,_⟩ := a.family.changes.first i
  obtain ⟨u,v⟩ := a.family.first d L i
  exact ⟨inferInstance,inferInstance,entry_family d L i,a.family.chart.first i,
    along_entry V h d L w.fast,u,v⟩

theorem former (j : Fin 9) (L : ProjectiveMarks.Window W (indexOf j)) (i : Fin 2) :
    Presentation V t (entry d L i) (within L i) (T.old j i) (V.slow.old j i) := by
  obtain ⟨_,w,_⟩ := a.family.changes.old j i
  obtain ⟨u,v⟩ := a.family.old d j L i
  exact ⟨inferInstance,inferInstance,entry_family d L i,a.family.chart.old j i,
    along_entry V h d L w.fast,u,v⟩

end
end EPI.Incidence.Coble.ModifiedCentre
