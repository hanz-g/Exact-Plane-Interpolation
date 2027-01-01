import EPIPaperIRulingMatch

/-! The old lift is the intrinsic point at infinity, with its label determined by the paired normal forms. -/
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

open EPI.Incidence.Coble.SpecialNode (fastLabel)
variable {m : SpecialNode.Window K}
abbrev SwiftSections (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  Certified (swiftStrict V t) (swiftTags (alphaActualSecondCenter V t) (oldIdeal a h)
    (swiftStrict V t) (gentleStrict V t) e) (centerIn V t) (SmoothFiber.centerMap V)

theorem seam_above (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    seam a h ≫ alphaActualSecondProjection V t = centerIn V t := by
  rw [ModifiedCentre.seam,Category.assoc,alpha_actual_old_lift_over_first]

theorem MatchesWindow.peak (w : MatchesWindow V t x m) (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    (∃! z : SpecOf K ⟶ (alphaActualSecondCenter V t).blowup,
      z ≫ alphaActualSecondProjection V t = x ≫ centerIn V t ∧ oldIdeal a h ≤ z.ker) ∧
    ∀ j, Mark (alphaActualSecondCenter V t) (oldIdeal a h) (swiftStrict V t) (gentleStrict V t)
      e (x ≫ centerIn V t) (x ≫ seam a h) j ↔ SpecialNode.OnSheet V m j := by
  have := BlowCenter.noetherian W
  obtain ⟨Y,p,q,v,s,g,u⟩ := w
  have l := from_actual a h s
  obtain ⟨γ,b⟩ := l.span.centered u (Scheme.Hom.le_ker_comp x (centerIn V t))
  have r := faithful (A:=ReesChange.Plane K) (B:=K) (b.chart.symm.trans g)
  rw [r] at b
  refine ⟨peak_unique l.span b,?_⟩
  obtain ⟨M,r₁,r₂⟩ := simultaneous l.span b l.fast l.slow l.entire l.same
  have z : (x ≫ seam a h) ≫ alphaActualSecondProjection V t = x ≫ centerIn V t := by
    rw [Category.assoc,seam_above]
  have d : oldIdeal a h ≤ (x ≫ seam a h).ker :=
    (Scheme.Hom.le_ker_comp _ _).trans (Scheme.Hom.le_ker_comp _ _)
  intro j
  rw [mark_iff r₁ r₂,and_iff_right z,label_peak M d]
  rfl

end
end EPI.Incidence.Coble.RulingPoint
