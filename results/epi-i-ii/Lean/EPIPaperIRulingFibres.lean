import EPIPaperIRulingReducedFibres

/-! The two actual reduced special fibers, all embeddings and reduced intersections, and the labeling of both circuits on the same modification. -/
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

open EPI.Incidence.Coble.OldNodes (CopiesOf inj)
open EPI.Incidence.Coble.SpecialUnion (special)
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

structure Diagram (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup))
    (θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup) : Prop where
  swift : SwiftSections a h ψ
  gentle : IsClosedImmersion θ ∧ θ ≫ alphaActualSecondProjection V t = centerIn V t ∧
    gentleBridge V t = θ.ker
  reduced : AlgebraicGeometry.IsReduced (swiftStrict V t ⊔ SpecialUnion.special V t).subscheme ∧
    AlgebraicGeometry.IsReduced (gentleStrict V t ⊔ SpecialUnion.special V t).subscheme
  fast_union : swiftStrict V t ⊔ SpecialUnion.special V t =
    (⨅ j, (swiftPiece a h j).ker) ⊓ (⨅ j, (ψ j).ker)
  fast_edges : ∃ g : CopiesOf K Marked.Label ≅
      ((⨅ j, (swiftPiece a h j).ker) ⊔ (⨅ j, (ψ j).ker)).subscheme,
    ∀ i, inj K i ≫ g.hom ≫ ((⨅ j, (swiftPiece a h j).ker) ⊔
      (⨅ j, (ψ j).ker)).subschemeι = swiftPoint a h i
  pairs : ∀ j : Fin 11, oldIdeal a h ⊔ (ψ j).ker =
    (swiftPoint a h (j.castAdd 11)).ker ⊓ (swiftPoint a h (j.natAdd 11)).ker
  loops : Function.Bijective visits ∧
      (∀ i, Joins a h ψ (longWalk i) (longVertices i) (longVertices (i+1))) ∧
      (∀ i, Joins a h ψ (shortWalk i) (shortVertices i) (shortVertices (i+1))) ∧
      Function.Injective longVertices ∧ Function.Injective shortVertices ∧
      (∀ i j, longVertices i = shortVertices j ↔ i = 0 ∧ j = 0) ∧
      longVertices 0 = lineV ∧ shortVertices 0 = lineV ∧
      (∀ x, (∃ i, longVertices i = x) ∨ ∃ i, shortVertices i = x)
  slow_union : gentleStrict V t ⊔ SpecialUnion.special V t = (gentlePiece a h).ker ⊓ θ.ker
  slow_edges : ∃ g : CopiesOf K Bool ≅ ((gentlePiece a h).ker ⊔ θ.ker).subscheme,
    ∀ i, inj K i ≫ g.hom ≫ ((gentlePiece a h).ker ⊔ θ.ker).subschemeι =
      OldNodes.slow V h.apart i ≫ seam a h

include o in
theorem diagram (l : LabelFrame.Atlas V) : ∃ ψ θ, Diagram a h ψ θ := by
  obtain ⟨⟨ψ,s⟩,_⟩ := actual a h l
  obtain ⟨θ,g⟩ := gentle_one a h l
  obtain ⟨f,k⟩ := swift_components o s
  obtain ⟨u,v⟩ := gentle_two o g.2.2
  refine ⟨ψ,θ,s,g,reduced o l,f,?_,SwiftSections.pair_ideal o s l,SwiftSections.circuits s l,u,v⟩
  rw [← k]
  exact (SpecialUnion.intersections o).1

end
end EPI.Incidence.Coble.RulingPoint
