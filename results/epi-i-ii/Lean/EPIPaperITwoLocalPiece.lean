import EPIPaperITwoResidue

/-! Disjoint closed families have exactly one nontrivial branch ideal at every point of the union. -/
namespace EPI.Incidence.Coble.TwoBranches
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
variable {I J : X.IdealSheafData} {x : X}

def Pieces (I : X.IdealSheafData) (Y : Scheme.{u}) : Prop :=
  ∀ x ∈ I.support, ∃ (p : Y ⟶ X) (y : Y), IsClosedImmersion p ∧ p y = x ∧
    I.stalkIdeal x = p.ker.stalkIdeal x

theorem support_range (f : Y ⟶ X) [IsClosedImmersion f] :
    (f.ker.support : Set X) = Set.range f := by
  rw [Scheme.Hom.support_ker, f.isClosedEmbedding.isClosed_range.closure_eq]

theorem single (f : Y ⟶ X) [IsClosedImmersion f] : Pieces f.ker Y := by
  intro x h
  obtain ⟨y,rfl⟩ := (support_range f).le h
  exact ⟨f,y,inferInstance,rfl,rfl⟩

theorem many {α : Type*} [Finite α] (p : α → (Y ⟶ X)) [∀ i, IsClosedImmersion (p i)]
    (d : ∀ i j, i ≠ j → Disjoint (Set.range (p i)) (Set.range (p j))) :
    Pieces (⨅ i, (p i).ker) Y := by
  intro x hx
  rw [mem_support_iff_stalkIdeal_ne_top,stalk_finite] at hx
  obtain ⟨i,y,eq⟩ : ∃ i y, p i y = x := by
    by_contra h
    apply hx
    exact top_unique (le_iInf fun i => (p i).stalkIdeal_ker_eq_top_of_notMem_range
      (fun ⟨y,e⟩ => h ⟨i,y,e⟩) |>.ge)
  refine ⟨p i,y,inferInstance,eq,?_⟩
  rw [stalk_finite]
  refine le_antisymm (iInf_le _ i) (le_iInf fun j => ?_)
  by_cases h : i = j
  · rw [h]
  rw [(p j).stalkIdeal_ker_eq_top_of_notMem_range
    (fun a => Set.disjoint_left.mp (d i j h) ⟨y,eq⟩ a)]
  exact le_top

end
end EPI.Incidence.Coble.TwoBranches
