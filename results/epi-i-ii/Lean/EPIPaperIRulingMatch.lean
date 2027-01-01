import EPIPaperIRulingLineChart

/-! Every fast node has its prescribed coordinate on an actual simultaneous presentation. -/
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

open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.CenterMeet (residue)
variable {j : Ten} {z : Fin 2 → K} {i : Fin 2}

open EPI.Incidence.Coble.OldNodes (factor star plane fast slow)
open EPI.Incidence.Coble.ModifiedCentre (seam Old)
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.FiberEquation (center)
variable {x : SpecOf K ⟶ (FiberEquation.center V).subscheme}

def MatchesWindow (V : Cover T s) (t : central e ⟶ BlowCenter.Surface W)
    (x : SpecOf K ⟶ (FiberEquation.center V).subscheme) (m : SpecialNode.Window K) :=
  ∃ (Y : Scheme.{u}) (p : Y ⟶ BlowCenter.Surface W) (q : Y ⟶ SpecOf (Polys (PowerSeries K)))
    (w : SpecOf K ⟶ Y), Presentation V t p q (SpecialNode.fast V m) (SpecialNode.slow V m) ∧
      w ≫ q = ofRing (CenterMeet.residue m.xy) ∧ w ≫ p = x ≫ centerIn V t

theorem matching_location (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    {α : Marked.Label} {P : Location K} (l : FastContacts.Reads e α P) :
    MatchesWindow V t (OldNodes.fast V h.apart α) (SpecialNode.fromFast P) := by
  have d := ProjectiveMarks.lifted a.family.changes
  have g := OldNodes.fast_place V h.apart l
  cases P with
  | plane z =>
    have c := OldNodes.endpoint V h.apart α
    have r : oldEnd α = none := by
      obtain ⟨k,rfl,_⟩ := l
      exact at_anchor k
    rw [r,OldNodes.at_first] at c
    obtain ⟨w,k,m⟩ := back_lift h c (z:=z) g
    exact ⟨_,_,_,w,ModifiedCentre.ordinary a h d
      (pullback.fst (outside W).ι (ModifiedCentre.chart K .last)) (pullback.snd _ _)
      .last pullback.condition,k,m⟩
  | above r i z =>
    obtain ⟨b,_,v⟩ := l
    obtain ⟨w,u,m⟩ := entry_special h d (chooseAll d (indexOf r)) (i:=i) (z:=z)
      (x:=OldNodes.fast V h.apart α ≫ (FiberEquation.center V).subschemeι) g v.1
    exact ⟨_,_,_,w,ModifiedCentre.former a h d r _ i,u,m.trans (Category.assoc _ _ _)⟩

theorem matching_node (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (m : SpecialNode.Singular e (SpecialNode.fast V)) :
    MatchesWindow V t (OldNodes.fast V h.apart (SpecialNode.fastLabel V (Quotient.mk _ m))) m.val := by
  obtain ⟨P,rfl⟩ := SpecialNode.fast_surj V m
  rw [SpecialNode.fast_representative]
  exact matching_location a h (FastContacts.read_spec P)

end
end EPI.Incidence.Coble.RulingPoint
