import EPIPaperISeamSections

/-! Assemble disjoint rows of labelled point divisors and transport a complete row across a relabelling. -/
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

variable {β : Type} [Fintype β]

theorem Cut.renumber (c : Cut b J p) (e : β ≃ α) : Cut b J (p ∘ e) where
  closed j := c.closed (e j)
  ground j := c.ground (e j)
  separate _ _ n := c.separate (e.injective.ne n)
  product := c.product.trans (e.prod_comp (fun i => (p i).ker)).symm

theorem Cut.between {D : X.IdealSheafData} {q : β → (SpecOf K ⟶ X)}
    (a : Cut b J p) (c : Cut b D q) (m : J ⊔ D = ⊤) (i : α) (j : β) :
    (p i).ker ⊔ (q j).ker = ⊤ := top_unique (m.ge.trans (sup_le_sup (a.le i) (c.le j)))

theorem Cut.combine {D : X.IdealSheafData} {q : β → (SpecOf K ⟶ X)}
    (a : Cut b J p) (c : Cut b D q) (m : J ⊔ D = ⊤) :
    Cut b (J * D) (Sum.elim p q) := by
  constructor
  · rintro (i|j)
    · exact a.closed i
    exact c.closed j
  · rintro (i|j)
    · exact a.ground i
    exact c.ground j
  · rintro (i|i) (j|j) n
    · exact a.separate (fun e => n (congrArg Sum.inl e))
    · exact a.between c m i j
    · exact c.between a ((sup_comm _ _).trans m) i j
    exact c.separate (fun e => n (congrArg Sum.inr e))
  rw [a.product,c.product,Fintype.prod_sum_type]
  rfl

theorem Cut.rows {D : α → X.IdealSheafData} {q : α → β → (SpecOf K ⟶ X)}
    (h : ∀ i, Cut b (D i) (q i)) (m : _root_.Pairwise (fun i j => D i ⊔ D j = ⊤)) :
    Cut b (∏ i, D i) (Function.uncurry q) := by
  refine ⟨fun i => (h i.1).closed i.2,fun i => (h i.1).ground i.2,?_,?_⟩
  · rintro ⟨i,k⟩ ⟨j,l⟩ n
    by_cases a : i = j
    · subst j
      exact (h i).separate (fun e : k = l => n (congrArg (Prod.mk i) e))
    exact (h i).between (h j) (m a) k l
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun i _ => (h i).product)

theorem away_product {D : α → X.IdealSheafData} (h : ∀ i, J ⊔ D i = ⊤) :
    J ⊔ (∏ i, D i) = ⊤ := by
  rw [sup_eq_top_iff_disjoint_support,disjoint_iff]
  apply bot_unique
  intro x hx
  have a : x ∈ ((∏ i, D i).support : Set X) := hx.2
  rw [coe_support_prod,Set.mem_iUnion] at a
  obtain ⟨i,a⟩ := a
  have r := disjoint_iff.mp (sup_eq_top_iff_disjoint_support.mp (h i))
  have m : x ∈ J.support ⊓ (D i).support := ⟨hx.1,a⟩
  rw [r] at m
  exact m

end
end EPI.Incidence.Coble.OldNodes
