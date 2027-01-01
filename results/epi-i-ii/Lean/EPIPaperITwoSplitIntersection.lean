import EPIPaperITwoChange

/-! Every reduced split seam gives the ground field as the common quotient at each attaching point. -/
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

open EPI.Incidence.Coble.OldNodes (Cut CopiesOf inj star)
variable {α : Type} [Fintype α] {b : Y ⟶ SpecOf K} {D : Y.IdealSheafData}
variable {p : α → (SpecOf K ⟶ Y)}

theorem disjoint_comp (g h : Z ⟶ Y) (f : Y ⟶ X) [IsClosedImmersion f]
    (d : Disjoint (Set.range g) (Set.range h)) :
    Disjoint (Set.range (g ≫ f)) (Set.range (h ≫ f)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨y,rfl⟩ ⟨z,e⟩
  exact Set.disjoint_left.mp d (Set.mem_range_self y) ⟨z,f.injective e⟩

theorem split (f : Y ⟶ X) [IsClosedImmersion f] (c : Cut b D p) :
    D.map f = ⨅ i, (p i ≫ f).ker := by
  have := c.closed_assembly
  rw [← c.kernel, map_ker, ← (OldNodes.assemble p ≫ f).iInf_ker_openCover_map_comp
    (sigmaOpenCover (fun _ : α => SpecOf K))]
  apply iInf_congr
  intro i
  change (inj K i ≫ OldNodes.assemble p ≫ f).ker = _
  rw [← Category.assoc (inj K i), show inj K i ≫ OldNodes.assemble p = p i from Sigma.ι_comp_desc _ _]

theorem split_pieces (f : Y ⟶ X) [IsClosedImmersion f] (c : Cut b D p) :
    Pieces (D.map f) (SpecOf K) := by
  have := c.closed
  rw [split f c]
  exact many (fun i => p i ≫ f) (fun _ _ n => disjoint_comp _ _ f (c.ranges n))

end
end EPI.Incidence.Coble.TwoBranches
