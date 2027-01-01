import EPIActualClosedTopSectionRestrictionNaturality
/-! A literal equation between genuine pulled ambient coefficients
and the genuine seam graph persists on the true smaller row and
smaller closed open, with its actual restricted ambient coefficient.
No independent frame or unit is chosen after refinement. -/
noncomputable section
namespace EPI.ActualAffineOpenPullbackCoefficient
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

private theorem actual_structural_pull_section_on_subopen
    {W X : Scheme.{u}} (f : W ⟶ X) {U : X.Opens} {T : W.Opens}
    (h : T≤f⁻¹ᵁ U) (s : Γ(X,U)) :
    W.presheaf.map (homOfLE h).op (f.app U s)=f.appLE U T h s := by
  rw [f.app_eq_appLE]
  exact ConcreteCategory.congr_hom (f.appLE_map (le_rfl : f⁻¹ᵁ U≤f⁻¹ᵁ U) (homOfLE h).op) s

theorem actual_closed_structural_graph_restriction
    {W X : Scheme.{u}} (f : W ⟶ X) {U V : X.Opens} (l : V≤U)
    {T S C : W.Opens} (hST : S≤T) (hT : T≤f⁻¹ᵁ U)
    (hS : S≤f⁻¹ᵁ V) (hC : T≤C)
    (z : Γ(X,U)) (z' : Γ(X,V)) (g : Γ(W,C))
    (hz : X.presheaf.map (homOfLE l).op z=z')
    (hGraph : W.presheaf.map (homOfLE hT).op (f.app U z)=W.presheaf.map (homOfLE hC).op g) :
    W.presheaf.map (homOfLE hS).op (f.app V z') =
      W.presheaf.map (homOfLE (hST.trans hC)).op g := by
  let r := W.presheaf.map (homOfLE hST).op
  have h₁ : f.appLE V S hS z'=f.appLE U S (hS.trans (f.preimage_mono l)) z :=
    (congrArg (f.appLE V S hS).hom hz).symm.trans
      (ConcreteCategory.congr_hom (f.map_appLE hS (homOfLE l).op) z)
  have h₂ : r (f.appLE U T hT z)=f.appLE U S (hST.trans hT) z :=
    ConcreteCategory.congr_hom (f.appLE_map hT (homOfLE hST).op) z
  have h₃ : r (W.presheaf.map (homOfLE hC).op g)=
      W.presheaf.map (homOfLE (hST.trans hC)).op g :=
    (ConcreteCategory.congr_hom (W.presheaf.map_comp (homOfLE hC).op (homOfLE hST).op) g).symm.trans
      (congrArg (fun k : S⟶C => W.presheaf.map k.op g) (Subsingleton.elim _ _))
  exact (actual_structural_pull_section_on_subopen f hS z').trans
    (h₁.trans (h₂.symm.trans
      ((congrArg r.hom (actual_structural_pull_section_on_subopen f hT z).symm).trans
        ((congrArg r.hom hGraph).trans h₃))))
end EPI.ActualAffineOpenPullbackCoefficient
