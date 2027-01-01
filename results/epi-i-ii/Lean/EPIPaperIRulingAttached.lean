import EPIPaperIRulingAtPeak

/-! Determine the global section through each of the twenty-two fast contacts by equality of actual scheme maps. -/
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
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}

theorem SwiftSections.at_window (s : SwiftSections a h ψ)
    {m : SpecialNode.Window K} (w : MatchesWindow V t x m)
    (k : x ≫ SmoothFiber.centerMap V = 𝟙 _) (j : Fin 11) :
    x ≫ seam a h = x ≫ ψ j ↔ SpecialNode.OnSheet V m j := by
  obtain ⟨u,r⟩ := w.peak a h
  have d := s.label x k j
  rw [← r]
  constructor
  · intro l
    rw [l]
    exact d
  intro g
  exact mark_injective u g d

theorem SwiftSections.attachment (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (α : Marked.Label) (j : Fin 11) :
    OldNodes.fast V h.apart α ≫ seam a h = OldNodes.fast V h.apart α ≫ ψ j ↔ bridgeEnd α = j := by
  obtain ⟨p,rfl⟩ := (fastLabel V).surjective α
  refine Quotient.inductionOn p ?_
  intro m
  exact (s.at_window (matching_node a h m) ((OldNodes.fast_cut V h.apart).ground _) j).trans
    (SpecialNode.fast_tag V l m j)

theorem SwiftSections.paired (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (α : Marked.Label) (j : Fin 11) :
    OldNodes.fast V h.apart α ≫ seam a h = OldNodes.fast V h.apart α ≫ ψ j ↔
      OnBridge j α := (s.attachment l α j).trans (at_bridge α j).symm

end
end EPI.Incidence.Coble.RulingPoint
