import Mathlib.AlgebraicGeometry.Properties

/-! Two literal structural sections on integral schemes agree on
EVERY actual common smaller open if their genuine restrictions agree
on one nonempty common open. This is a section equality, not a
choice of rational coefficient or a frame-trivialization assumption. -/
noncomputable section
namespace EPI.ActualAffineOpenPullbackCoefficient
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}}

private theorem actual_structure_res_twice
    {S H U : X.Opens} (l : S≤H) (h : H≤U) (a : Γ(X,U)) :
    X.presheaf.map (homOfLE l).op (X.presheaf.map (homOfLE h).op a) =
      X.presheaf.map (homOfLE (l.trans h)).op a :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE h).op (homOfLE l).op) a).symm.trans
    (congrArg (fun g : S⟶U => X.presheaf.map g.op a) (Subsingleton.elim _ _))

theorem actual_integral_structure_sections_equal_on_common_open
    [IsIntegral X] {A B S : X.Opens} (h₀ : S≤A) (h₁ : S≤B)
    (hS : (S : Set X).Nonempty) (a : Γ(X,A)) (b : Γ(X,B))
    (he : X.presheaf.map (homOfLE h₀).op a=X.presheaf.map (homOfLE h₁).op b) :
    X.presheaf.map (homOfLE (inf_le_left : A⊓B≤A)).op a =
      X.presheaf.map (homOfLE (inf_le_right : A⊓B≤B)).op b := by
  let H := A⊓B
  let j : S⟶H := homOfLE (le_inf h₀ h₁)
  let _ : Nonempty S := hS.to_subtype
  apply AlgebraicGeometry.map_injective_of_isIntegral X j
  exact (actual_structure_res_twice (le_inf h₀ h₁) inf_le_left a).trans
    (he.trans (actual_structure_res_twice (le_inf h₀ h₁) inf_le_right b).symm)

theorem actual_integral_structure_sections_equal_on_every_refinement
    [IsIntegral X] {A B S T : X.Opens} (h₀ : S≤A) (h₁ : S≤B)
    (hS : (S : Set X).Nonempty) (a : Γ(X,A)) (b : Γ(X,B))
    (he : X.presheaf.map (homOfLE h₀).op a=X.presheaf.map (homOfLE h₁).op b)
    (k₀ : T≤A) (k₁ : T≤B) :
    X.presheaf.map (homOfLE k₀).op a=X.presheaf.map (homOfLE k₁).op b := by
  let hT : T≤A⊓B := le_inf k₀ k₁
  have h := actual_integral_structure_sections_equal_on_common_open h₀ h₁ hS a b he
  exact (actual_structure_res_twice hT inf_le_left a).symm.trans
    ((congrArg (X.presheaf.map (homOfLE hT).op).hom h).trans
      (actual_structure_res_twice hT inf_le_right b))

end EPI.ActualAffineOpenPullbackCoefficient
