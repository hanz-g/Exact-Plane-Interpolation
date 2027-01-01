import EPIPaperIEulerCrossings

/-! The exceptional ruling contributes exactly one per section, with no multiplicities. -/
namespace EPI.Incidence.Coble.CurveEuler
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

open EPI.Incidence.Coble.OldNodes (CopiesOf inj)
open EPI.Incidence.Coble.SpecialUnion (special)
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}


open EPI.Incidence.Coble.RulingPoint (Diagram SwiftSections)

open EPI.Incidence.Coble.TwoBranches
variable (d : ModifiedFamily.Simultaneous a h)

open EPI.Incidence.Coble.Thickness (diskMap)
open EPI.Incidence.Coble.SpecialUnion (direction parametrization)

attribute [local instance] groundOver

theorem new_values (r : CurveField.Rational V) (g : Diagram a h ψ θ) :
    Value K (swiftBridge V t).pushforwardSubscheme 2 11 ∧
    Value K (gentleBridge V t).pushforwardSubscheme 2 1 := by
  have := BlowCenter.noetherian W
  have := alpha_actual_second_center_closed (V:=V) h
  obtain ⟨b,hb⟩ := r
  have := g.swift.closed
  have := g.gentle.1
  have v (l : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)
      [IsClosedImmersion l] (w : l ≫ alphaActualSecondProjection V t = RulingPoint.centerIn V t) :
      Value K l.ker.pushforwardSubscheme 2 1 := by
    refine rational_value l b ?_
    change l ≫ diskMap V t ≫ fieldMap K = _
    rw [diskMap,← Category.assoc,← Category.assoc,w,RulingPoint.centerIn,Category.assoc _ t (BlowCenter.family W),
      h.square.w,hb,Category.assoc,Category.assoc,closed_base,Category.comp_id]
    rfl
  have u : swiftBridge V t = ⨅ i, (ψ i).ker := g.swift.kernel rfl
  rw [u,g.gentle.2.2]
  exact ⟨separate_images ψ (fun _ _ n => g.swift.disjoint n)
    (fun i => v (ψ i) (g.swift.above i)) le_rfl, v θ g.gentle.2.1⟩

end
end EPI.Incidence.Coble.CurveEuler
