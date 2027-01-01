import EPINativeOriginalSwiftSingleBridgeSeam
import EPIPaperITwoOldLines

/-! The actual original twenty-one vertex ideal sheaves retain the full
scheme-theoretic graph: an original edge is its literal labelled point,
and distinct nonadjacent actual components have unit sum. -/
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
open EPI.Incidence.Coble.TwoBranches (support_range separate_old)

def actualSwiftVertexIdeal (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t))
    (A : Vertex) : (AlphaActualSecond V t).IdealSheafData :=
  Sum.elim (fun i ↦ (swiftPiece a h (OldNodes.position i)).ker)
    (fun j ↦ (ψ j).ker) A

private theorem actual_old_bridge_join
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (α : Marked.Label) (i : Option (Fin 9)) (j : Fin 11)
    (hi : oldEnd α = i) (hj : bridgeEnd α = j) :
    (swiftPiece a h (OldNodes.position i)).ker ⊔ (ψ j).ker =
      (swiftPoint a h α).ker := by
  rw [actual_swift_single_old_bridge_intersection o s l i j]
  rcases (at_bridge α j).mpr hj with h₀|h₁
  · rw [← h₀, ite_eq_left hi]
  have hdistinct : oldEnd (j.castAdd 11) ≠ oldEnd (j.natAdd 11) := by
    exact (by decide +kernel : ∀ k : Fin 11, oldEnd (k.castAdd 11) ≠ oldEnd (k.natAdd 11)) j
  have hnat : oldEnd (j.natAdd 11) = i := h₁ ▸ hi
  have hn : oldEnd (j.castAdd 11) ≠ i := fun hz ↦ hdistinct (hz.trans hnat.symm)
  rw [ite_eq_right hn, ← h₁, ite_eq_left hi]

theorem actual_swift_vertex_intersection_of_join
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (α : Marked.Label) (A B : Vertex) (hJoin : FastContacts.joins α A B) :
    actualSwiftVertexIdeal a h ψ A ⊔ actualSwiftVertexIdeal a h ψ B =
      (swiftPoint a h α).ker := by
  rcases hJoin with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact actual_old_bridge_join o s l α _ _ rfl rfl
  rw [sup_comm]
  exact actual_old_bridge_join o s l α _ _ rfl rfl

private theorem actual_closed_kernel_sup_top {X Y Z : Scheme.{u}}
    (p : Y ⟶ X) (q : Z ⟶ X) [IsClosedImmersion p] [IsClosedImmersion q]
    (hd : Disjoint (Set.range p) (Set.range q)) : p.ker ⊔ q.ker = ⊤ := by
  apply (support_eq_bot_iff _).mp
  rw [support_sup]
  apply le_antisymm _ bot_le
  intro x hx
  have h0 : x ∈ p.ker.support := hx.1
  have h1 : x ∈ q.ker.support := hx.2
  have h0' : x ∈ Set.range p := (support_range p).le h0
  have h1' : x ∈ Set.range q := (support_range q).le h1
  exact (Set.disjoint_left.mp hd h0' h1').elim

private theorem actual_old_bridge_miss
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (i : Option (Fin 9)) (j : Fin 11)
    (hNo : ¬ ∃ α : Marked.Label, FastContacts.joins α (.inl i) (.inr j)) :
    (swiftPiece a h (OldNodes.position i)).ker ⊔ (ψ j).ker = ⊤ := by
  have h0 : oldEnd (j.castAdd 11) ≠ i := by
    intro h0
    exact hNo ⟨j.castAdd 11, .inl ⟨congrArg Sum.inl h0.symm,
      congrArg Sum.inr ((at_bridge (j.castAdd 11) j).mp (.inl rfl)).symm⟩⟩
  have h1 : oldEnd (j.natAdd 11) ≠ i := by
    intro h1
    exact hNo ⟨j.natAdd 11, .inl ⟨congrArg Sum.inl h1.symm,
      congrArg Sum.inr ((at_bridge (j.natAdd 11) j).mp (.inr rfl)).symm⟩⟩
  rw [actual_swift_single_old_bridge_intersection o s l i j, ite_eq_right h0, ite_eq_right h1]

theorem actual_swift_vertex_intersection_of_no_join
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (A B : Vertex) (hne : A ≠ B)
    (hNo : ¬ ∃ α : Marked.Label, FastContacts.joins α A B) :
    actualSwiftVertexIdeal a h ψ A ⊔ actualSwiftVertexIdeal a h ψ B = ⊤ := by
  let : IsLocallyNoetherian (Surface W) := BlowCenter.noetherian W
  let : IsClosedImmersion (centerIn V t) := alpha_actual_second_center_closed (V:=V) h
  cases A with
  | inl i =>
    cases B with
    | inl j =>
      let : IsClosedImmersion (swiftPiece a h (OldNodes.position i)) :=
        (SpecialUnion.embeddings a h).1 _
      let : IsClosedImmersion (swiftPiece a h (OldNodes.position j)) :=
        (SpecialUnion.embeddings a h).1 _
      have hne' : OldNodes.position i ≠ OldNodes.position j := fun hk ↦
        hne (congrArg Sum.inl (OldNodes.position.injective hk))
      exact actual_closed_kernel_sup_top _ _
        (separate_old a h _ _ hne')
    | inr j =>
      exact actual_old_bridge_miss o s l i j hNo
  | inr i =>
    cases B with
    | inl j =>
      rw [sup_comm]
      apply actual_old_bridge_miss o s l j i
      rintro ⟨α,hα⟩
      rcases hα with hα|hα
      · exact hNo ⟨α, .inr hα⟩
      exact hNo ⟨α, .inl hα⟩
    | inr j =>
      let : IsClosedImmersion (ψ i) := s.closed i
      let : IsClosedImmersion (ψ j) := s.closed j
      exact actual_closed_kernel_sup_top _ _
        (s.disjoint (fun hk ↦ hne (congrArg Sum.inr hk)))

end
end EPI.Incidence.Coble.RulingPoint
