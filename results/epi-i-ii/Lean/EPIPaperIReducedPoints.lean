import EPIPaperITangentSections

/-! A split reduced finite intersection and its scheme-theoretic image under a closed immersion. -/
namespace EPI.Incidence.Coble.MarkLine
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

def Points (b : X ⟶ SpecOf K) (J : X.IdealSheafData) (α : Type) [Fintype α] : Prop :=
  ∃ p : α → (SpecOf K ⟶ X), (∀ a, IsClosedImmersion (p a) ∧ p a ≫ b = 𝟙 _) ∧
    _root_.Pairwise (fun a c => (p a).ker ⊔ (p c).ker = ⊤) ∧ J = ⨅ a, (p a).ker

theorem Points.product {p : α → (SpecOf K ⟶ X)}
    (h : _root_.Pairwise (fun a c => (p a).ker ⊔ (p c).ker = ⊤)) :
    (∏ a, (p a).ker) = ⨅ a, (p a).ker := by
  have g : (↑(Finset.univ : Finset α) : Set α).Pairwise
      (fun i j => Disjoint (p i).ker.support (p j).ker.support) :=
    fun i _ j _ n => sup_eq_top_iff_disjoint_support.mp (h n)
  simpa only [Finset.mem_univ,iInf_pos] using
    prod_eq_iInf_of_pairwise_disjoint_support (I:=fun a => (p a).ker) g

theorem Points.image (f : X ⟶ Y) [IsClosedImmersion f] (g : Y ⟶ SpecOf K)
    (e : f ≫ g = b) (h : Points b J α) : Points g (J.map f) α := by
  obtain ⟨p,c,k,rfl⟩ := h
  have v (i) := (c i).1
  refine ⟨fun i => p i ≫ f,fun i => ⟨inferInstance,by rw [Category.assoc,e,(c i).2]⟩,?_,?_⟩
  · intro i j n
    dsimp only
    rw [ModifiedCentre.misses_iff,comap_comp,ProjectiveMarks.pull_kernel]
    exact (ModifiedCentre.misses_iff _ _).mp (k n)
  rw [(map_gc f).u_iInf]
  simp only [map_ker]

theorem Points.cut (f : X ⟶ Y) [IsClosedImmersion f] (g : Y ⟶ SpecOf K)
    (e : f ≫ g = b) {I : Y.IdealSheafData} (h : Points b (I.comap f) α) :
    Points g (I ⊔ f.ker) α := by
  rw [← map_comap_of_isClosedImmersion]
  exact h.image f g e

end
end EPI.Incidence.Coble.MarkLine
