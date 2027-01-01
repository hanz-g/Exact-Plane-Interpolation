import EPIPaperICommonThicknessAlongRoute

/-! I, §7.1. Read the two exponents from the labelled contraction and the four given arcs. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. The four chosen normalization parameters lift through the four original end attachments. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open Coordinate
variable {Z : Scheme.{u}} {k : Z ⟶ Y} {b : Z ⟶ Spec (.of K)}
    {π : X ⟶ Spec (.of (PowerSeries K))}
    {ρ : E ⟶ Spec (.of K)} {m : Spec (.of K) ⟶ E}
    {D : FourPoint ρ m b} {c : X ⟶ Y} {C : Configuration E π}

/-- Keep the root map and all four ends of this particular normalization. -/
structure Identified (C : Configuration E π) (c : X ⟶ Y) (k : Z ⟶ Y)
    (D : FourPoint ρ m b) : Prop where
  collapsed : C.Collapses c
  root : C.line lineV ≫ c = D.ν ≫ k
  labels : ∀ i, C.line lineV (D.q i (closedPoint K)) = C.cut (EPI.Incidence.Coble.AlgebraicGerm.FastModel.ends i)

theorem Identified.through (s : Identified C c k D)
    {f : Spec (.of (PowerSeries K)) ⟶ E} {i : Fin 4} (e : Completion.center K ≫ f = D.q i) :
    Through c (C.cut (EPI.Incidence.Coble.AlgebraicGerm.FastModel.ends i)) (f ≫ D.ν) k := by
  refine ⟨f ≫ C.line lineV,?_,by rw [Category.assoc,s.root,Category.assoc]⟩
  change C.line lineV (f (closedPoint (PowerSeries K))) = _
  rw [Completion.arc_point e,s.labels]

theorem Identified.four_arcs (s : Identified C c k D) (A : Reciprocal D) :
    Through c (C.cut (longRoute.label 0)) (A.branch 0 ≫ D.ν) k ∧
    Through c (C.cut (longRoute.label 15)) (A.branch 1 ≫ D.ν) k ∧
    Through c (C.cut (shortRoute.label 0)) (A.branch 2 ≫ D.ν) k ∧
    Through c (C.cut (shortRoute.label 5)) (A.lastBranch ≫ D.ν) k :=
  ⟨s.through (A.at_branch 0),s.through (A.at_branch 1),s.through (A.at_branch 2),
    s.through A.at_last⟩
end

section
/-! I, §7.1. On the identified normalization both orders are forced, with units in the original disk. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open Coordinate
variable {Z : Scheme.{u}} {k : Z ⟶ Y} {b : Z ⟶ Spec (.of K)}
    {π : X ⟶ Spec (.of (PowerSeries K))}
    {ρ : E ⟶ Spec (.of K)} {m : Spec (.of K) ⟶ E}
    {D : FourPoint ρ m b} {c : X ⟶ Y} {C : Configuration E π}
variable [IsAlgClosed K] [E.Over (Spec (.of K))]
    [AlgebraicGeometry.IsIntegral E] [AlgebraicGeometry.IsNoetherian E]
    [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))] [IsProper (E ↘ Spec (.of K))]
    [AlgebraicGeometry.IsIntegral X] [Flat π]
    [IsSeparated ρ] [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    {π' : Y ⟶ Spec (.of (PowerSeries K))}

theorem Identified.both (s : Identified C c k D) (base : c ≫ π' = π) (A : Reciprocal D)
    (l : Lift k π' A.longPair) (r : Lift k π' A.shortPair) :
    Measured C longRoute c l ∧ Measured C shortRoute c r := by
  obtain ⟨a,b,u,v⟩ := s.four_arcs A
  exact ⟨measure C _ base s.collapsed a b l,measure C _ base s.collapsed u v r⟩

theorem Identified.powers (s : Identified C c k D) (base : c ≫ π' = π) (A : Reciprocal D)
    (l : Lift k π' A.longPair) (r : Lift k π' A.shortPair) :
    (∃ w, IsUnit w ∧ l.c = PowerSeries.X^16 * w) ∧
    (∃ w, IsUnit w ∧ r.c = PowerSeries.X^6 * w) := by
  obtain ⟨u,v⟩ := s.both base A l r
  exact ⟨u.1,v.1⟩
end

end
end EPI.FastChain.Thickness
