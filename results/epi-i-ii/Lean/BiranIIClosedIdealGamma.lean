import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! Global vanishing on a closed subscheme, phrased directly on the subscheme. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
variable {X : Scheme.{u}}

theorem mem_closedIdealGamma_iff {ι : Type*} (J : X.IdealSheafData)
    (U : ι → X.affineOpens) (cover : (⨆ i, (U i).val) = ⊤) (s : Γ(X, ⊤)) :
    s ∈ RingHom.ker J.subschemeι.appTop.hom ↔
      ∀ i, X.presheaf.map (homOfLE (le_top : (U i).val ≤ ⊤)).op s ∈ J.ideal (U i) := by
  let f := J.subschemeι
  have localTest (i : ι) :
      X.presheaf.map (homOfLE (le_top : (U i).val ≤ ⊤)).op s ∈ J.ideal (U i) ↔
      J.subscheme.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ (U i).val ≤ ⊤)).op (f.appTop s) = 0 := by
    rw [← J.ker_subschemeι_app (U i)]
    change (X.presheaf.map (homOfLE (le_top : (U i).val ≤ ⊤)).op ≫ f.app (U i).val) s = 0 ↔ _
    rw [f.naturality]
    rfl
  change f.appTop s = 0 ↔ _
  constructor
  · intro h i
    exact (localTest i).2 (by rw [h, map_zero])
  · intro h
    apply J.subscheme.sheaf.eq_of_locally_eq' (fun i => f ⁻¹ᵁ (U i).val) ⊤
      (fun _ => homOfLE le_top) (f.iSup_preimage_eq_top cover).ge
    intro i
    rw [map_zero]
    exact (localTest i).1 (h i)

end
end BiranII
