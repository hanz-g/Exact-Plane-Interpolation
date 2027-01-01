import EPIPaperISeamLabelling

/-! The labels of a reduced split divisor are in bijection with all points of its scheme-theoretic support. -/
namespace EPI.Incidence.Coble.OldNodes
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

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing

variable {X Y : Scheme.{u}} {α : Type} [Fintype α]
variable {b : X ⟶ SpecOf K} {J : X.IdealSheafData}

variable {p : α → (SpecOf K ⟶ X)}

def star (K : Type u) [Field K] : SpecOf K := (default : PrimeSpectrum K)

theorem field_unique (x : SpecOf K) : x = star K :=
  @Subsingleton.elim (PrimeSpectrum K) _ x (star K)

theorem Cut.ranges (c : Cut b J p) {i j : α} (n : i ≠ j) :
    Disjoint (Set.range (p i)) (Set.range (p j)) := by
  have v := c.closed
  have h := disjoint_iff.mp (sup_eq_top_iff_disjoint_support.mp (c.separate n))
  refine Set.disjoint_left.mpr fun x g t => ?_
  have r (k) : Set.range (p k) ⊆ ((p k).ker.support : Set X) := by
    rw [Scheme.Hom.support_ker];exact subset_closure
  have d : x ∈ (p i).ker.support ⊓ (p j).ker.support := ⟨r _ g,r _ t⟩
  rw [h] at d
  exact d

theorem Cut.member (c : Cut b J p) (x : X) :
    x ∈ J.support ↔ ∃ i, p i (star K) = x := by
  change x ∈ (J.support : Set X) ↔ _
  rw [c.product,coe_support_prod,Set.mem_iUnion]
  apply exists_congr
  intro i
  have := c.closed i
  rw [Scheme.Hom.support_ker,(p i).isClosedEmbedding.isClosed_range.closure_eq]
  exact ⟨fun ⟨y,h⟩ => field_unique y ▸ h,fun h => ⟨_,h⟩⟩

def Cut.labels (c : Cut b J p) : α ≃ ↥J.support :=
  Equiv.ofBijective (fun i => ⟨p i (star K),(c.member _).mpr ⟨i,rfl⟩⟩) (by
    constructor
    · intro i j n
      by_contra h
      exact Set.disjoint_left.mp (c.ranges h) (Set.mem_range_self (star K))
        ⟨_,(Subtype.mk.inj n).symm⟩
    rintro ⟨x,h⟩
    obtain ⟨i,rfl⟩ := (c.member x).mp h
    exact ⟨i,rfl⟩)

theorem Cut.size (c : Cut b J p) : Nat.card ↥J.support = Fintype.card α := by
  rw [← Nat.card_congr c.labels,Nat.card_eq_fintype_card]

end
end EPI.Incidence.Coble.OldNodes
