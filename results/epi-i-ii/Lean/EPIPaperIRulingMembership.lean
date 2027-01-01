import EPIPaperIRulingTwoContacts

/-! Read both endpoints as membership in the images of the components of the second blowup. -/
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
theorem original_end (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (α : Marked.Label) (i : Option (Fin 9)) :
    swiftPoint a h α (star K) ∈ Set.range (swiftPiece a h (position i)) ↔ oldEnd α = i := by
  let m := SpecialUnion.parametrization h.apart (position i)
  let b := alphaActualSecondOldLift a h
  have r : IsClosedImmersion b := alpha_actual_old_lift_closed a h
  have : IsClosedImmersion (m ≫ b) := (SpecialUnion.embeddings a h).1 _
  have : IsClosedImmersion m := IsClosedImmersion.of_comp m b
  rw [← OldNodes.is_endpoint V h.apart α i,← SpecialUnion.param_kernel h.apart]
  have hset : ((m.ker.support : Set (central e))) = Set.range m := by
    rw [Scheme.Hom.support_ker,m.isClosedEmbedding.isClosed_range.closure_eq]
  change b ((FiberEquation.center V).subschemeι (OldNodes.fast V h.apart α (star K))) ∈ Set.range (m ≫ b) ↔ (FiberEquation.center V).subschemeι (OldNodes.fast V h.apart α (star K)) ∈ (m.ker.support : Set (central e))
  rw [hset]
  exact ⟨fun ⟨x,l⟩ => ⟨x,b.isClosedEmbedding.injective l⟩,
    fun ⟨x,l⟩ => ⟨x,congrArg b l⟩⟩

theorem SwiftSections.end_test (s : SwiftSections a h ψ)
    (l : LabelFrame.Atlas V) (α : Marked.Label) (j : Fin 11) :
    swiftPoint a h α (star K) ∈ Set.range (ψ j) ↔ bridgeEnd α = j := by
  have := BlowCenter.noetherian W
  have := alpha_actual_second_center_closed (V:=V) h
  have z (i : Fin 11) (k : bridgeEnd α = i) :
      swiftPoint a h α (star K) ∈ Set.range (ψ i) := by
    rw [swiftPoint,(s.attachment l α i).mpr k]
    exact Set.mem_range_self _
  refine ⟨fun r => ?_,z j⟩
  by_contra p
  exact Set.disjoint_left.mp (s.disjoint p) (z _ rfl) r

end
end EPI.Incidence.Coble.RulingPoint
