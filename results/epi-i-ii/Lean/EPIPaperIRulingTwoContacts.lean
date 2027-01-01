import EPIPaperIRulingUnionTest

/-! Each of the eleven true sections meets the old transform in its assigned reduced pair, scheme-theoretically. -/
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

open EPI.Incidence.Coble.SpecialUnion (swiftJoin gentleJoin swiftPiece gentlePiece)
variable (o : Old a h)

abbrev swiftPoint (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (α : Marked.Label) :=
  OldNodes.fast V h.apart α ≫ seam a h

theorem SwiftSections.on_pair (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    {α : Marked.Label} {j : Fin 11} (k : OnBridge j α) :
    oldIdeal a h ⊔ (ψ j).ker ≤ (swiftPoint a h α).ker := by
  refine sup_le ((Scheme.Hom.le_ker_comp _ _).trans (Scheme.Hom.le_ker_comp _ _)) ?_
  rw [swiftPoint,(s.paired l α j).mpr k]
  exact Scheme.Hom.le_ker_comp _ _

include o in
theorem SwiftSections.pair_ideal (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (j : Fin 11) :
    oldIdeal a h ⊔ (ψ j).ker =
      (swiftPoint a h (j.castAdd 11)).ker ⊓ (swiftPoint a h (j.natAdd 11)).ker := by
  have := BlowCenter.noetherian W
  have := alpha_actual_second_center_closed (V:=V) h
  have e : swiftBridge V t = ⨅ j, (ψ j).ker := s.kernel rfl
  apply le_antisymm (le_inf (s.on_pair l (.inl rfl)) (s.on_pair l (.inr rfl)))
  apply order_of_local
  intro R _ _ z g
  obtain ⟨g₁,g₂⟩ := sup_le_iff.mp g
  have k : swiftJoin a h ≤ z.ker := by
    rw [swiftJoin,← SpecialUnion.swift_old o,e]
    exact sup_le (sup_le ((s.inside j).trans g₂) g₁) ((iInf_le _ j).trans g₂)
  obtain ⟨w,r⟩ := (SpecialUnion.intersections o).1
  obtain ⟨α,m⟩ := of_split (c:=swiftPoint a h) w r z k
  have v := s.on_pair l ((at_bridge α (bridgeEnd α)).mpr rfl)
  have y : bridgeEnd α = j := s.through (le_sup_right.trans (v.trans m)) g₂
  rcases (at_bridge α j).mpr y with rfl|rfl
  · exact inf_le_left.trans m
  exact inf_le_right.trans m

end
end EPI.Incidence.Coble.RulingPoint
