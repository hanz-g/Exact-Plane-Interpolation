import EPIPaperITwoLocus

/-! Count all non-domain stalks on the actual curves and exhibit the same split node at each. -/
namespace EPI.Incidence.Coble.TwoBranches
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

structure SplitCurve (K : Type u) [Field K] (n : ℕ) (Y : Scheme.{u}) : Prop where
  count : Nat.card (crossingsOf Y) = n
  at_crossing : ∀ y : crossingsOf Y,
    IsClosed {y.val} ∧ Nonempty (↑(Y.presheaf.stalk y.val) ≃+* Node K)
  off : ∀ y : Y, IsDomain (Y.presheaf.stalk y) → LinearStalk K (Y.presheaf.stalk y)

omit [CharZero K] in
theorem LocalForm.count {Z : Scheme.{u}} {I J : Z.IdealSheafData} {n : ℕ}
    (w : LocalForm K I J) (u : Nat.card ↥J.support = n) :
    SplitCurve K n I.subscheme where
  count := (Nat.card_congr w.points).trans u
  at_crossing := w.ordinary
  off y d := w.away y (fun t => (w.detect y).mpr t d)

include o in
theorem exactly (r : CurveField.Rational V) (d : Diagram a h ψ θ) :
    SplitCurve K 22 (swiftStrict V t ⊔ SpecialUnion.special V t).subscheme ∧
    SplitCurve K 2 (gentleStrict V t ⊔ SpecialUnion.special V t).subscheme := by
  obtain ⟨c,b⟩ := both o r d
  exact ⟨c.count (sizes o).1,b.count (sizes o).2⟩

end
end EPI.Incidence.Coble.TwoBranches
