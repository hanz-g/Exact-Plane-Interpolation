import EPIPaperIRulingCycles

/-! The two vertices of the slow fiber are joined in exactly two reduced points. -/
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

theorem gentle_one (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (l : LabelFrame.Atlas V) :
    ∃ g : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup,
      IsClosedImmersion g ∧ g ≫ alphaActualSecondProjection V t = centerIn V t ∧
      gentleBridge V t = g.ker := by
  have := BlowCenter.noetherian W
  have := alpha_actual_second_center_closed (V:=V) h
  obtain ⟨_,g,w⟩ := actual a h l
  refine ⟨g 0,w.closed _,w.above 0,?_⟩
  have k : gentleBridge V t = ⨅ i, (g i).ker := w.kernel rfl
  rw [k]
  exact le_antisymm (iInf_le _ 0) (le_iInf fun i => by rw [Subsingleton.elim i 0])

include o in
theorem gentle_two (k : gentleBridge V t = θ.ker) :
    gentleStrict V t ⊔ SpecialUnion.special V t = (gentlePiece a h).ker ⊓ θ.ker ∧
    ∃ g : CopiesOf K Bool ≅ ((gentlePiece a h).ker ⊔ θ.ker).subscheme,
      ∀ i, inj K i ≫ g.hom ≫ ((gentlePiece a h).ker ⊔ θ.ker).subschemeι =
        OldNodes.slow V h.apart i ≫ seam a h := by
  rw [← k]
  exact ⟨(SpecialUnion.fibres o).2,(SpecialUnion.intersections o).2⟩

include o in
theorem swift_components (s : SwiftSections a h ψ) :
    swiftStrict V t ⊔ SpecialUnion.special V t = (⨅ j, (swiftPiece a h j).ker) ⊓ (⨅ j, (ψ j).ker) ∧
    swiftJoin a h = (⨅ j, (swiftPiece a h j).ker) ⊔ (⨅ j, (ψ j).ker) := by
  have := alpha_actual_second_center_closed (V:=V) h
  have k : swiftBridge V t = ⨅ j, (ψ j).ker := s.kernel rfl
  rw [← k]
  exact ⟨(SpecialUnion.fibres o).1,rfl⟩

end
end EPI.Incidence.Coble.RulingPoint
