import EPIPaperIRulingMembership

/-! The 16- and 6-cycles use distinct actual contacts, and share only the strict transform of the line. -/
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

open EPI.Incidence.Coble.OldNodes (position)

def Joins (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup))
    (α : Marked.Label) (A B : Vertex) : Prop :=
  ∃ i j, swiftPoint a h α (star K) ∈ Set.range (swiftPiece a h (position i)) ∧
    swiftPoint a h α (star K) ∈ Set.range (ψ j) ∧
    ((A = .inl i ∧ B = .inr j) ∨ (B = .inl i ∧ A = .inr j))

theorem SwiftSections.join_test (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (α : Marked.Label) (A B : Vertex) :
    Joins a h ψ α A B ↔ FastContacts.joins α A B := by
  simp only [Joins,original_end,s.end_test l,FastContacts.joins]
  simp

theorem SwiftSections.circuits (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V) :
    Function.Bijective visits ∧
      (∀ i, Joins a h ψ (longWalk i) (longVertices i) (longVertices (i+1))) ∧
      (∀ i, Joins a h ψ (shortWalk i) (shortVertices i) (shortVertices (i+1))) ∧
      Function.Injective longVertices ∧ Function.Injective shortVertices ∧
      (∀ i j, longVertices i = shortVertices j ↔ i = 0 ∧ j = 0) ∧
      longVertices 0 = lineV ∧ shortVertices 0 = lineV ∧
      (∀ x, (∃ i, longVertices i = x) ∨ ∃ i, shortVertices i = x) :=
  ⟨walks.2.2.1,fun i => (s.join_test l _ _ _).mpr (consecutive.1 i),
    fun i => (s.join_test l _ _ _).mpr (consecutive.2 i),vertices_simple.1,
    vertices_simple.2.1,vertices_simple.2.2,rfl,rfl,all_vertices⟩

end
end EPI.Incidence.Coble.RulingPoint
