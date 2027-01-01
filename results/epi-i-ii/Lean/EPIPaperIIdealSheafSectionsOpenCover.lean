import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! Membership in one actual ideal sheaf is local on any open cover,
including a cover with a nonaffine arm. Use only the true section
pullback to the closed subscheme, not construction of a glued ideal. -/
namespace EPIPaperI.IdealSheafSectionsOpenCover
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false

universe u v
variable {X : Scheme.{u}} {ι : Type v}

theorem mem_sections_top_iff_open_cover
    (J : X.IdealSheafData) (U : ι → X.Opens)
    (cover : (⨆ i, U i) = ⊤) (s : Γ(X, ⊤)) :
    s ∈ J.sections ⊤ ↔
      ∀ i, X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s ∈ J.sections (U i) := by
  let f := J.subschemeι
  have localTest (i : ι) :
      X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s ∈ J.sections (U i) ↔
      J.subscheme.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U i ≤ ⊤)).op (f.appTop s) = 0 := by
    rw [J.mem_sections_iff]
    change (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op ≫ f.app (U i)) s = 0 ↔ _
    rw [f.naturality]
    rfl
  rw [J.mem_sections_iff]
  change f.appTop s = 0 ↔ _
  constructor
  · intro h i
    exact (localTest i).2 (by rw [h, map_zero])
  · intro h
    apply J.subscheme.sheaf.eq_of_locally_eq' (fun i => f ⁻¹ᵁ U i) ⊤
      (fun _ => homOfLE le_top) (f.iSup_preimage_eq_top cover).ge
    intro i
    rw [map_zero]
    exact (localTest i).1 (h i)

end EPIPaperI.IdealSheafSectionsOpenCover
