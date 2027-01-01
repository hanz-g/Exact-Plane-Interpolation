import EPIActualRefinementPointResidue

/-! Reading a global regular function through any actual open
containing the same field-valued point gives precisely its actual
global field value. This keeps the literal ring map. -/
noncomputable section
namespace EPI.ActualAffineRefinementCoefficientNaturality
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_field_point_global_scalar_restriction
    {X : Scheme.{u}} {K : Type u} [Field K]
    (p : Spec (CommRingCat.of K) ⟶ X) (U : X.Opens)
    (hU : (⊤ : (Spec (CommRingCat.of K)).Opens)≤p⁻¹ᵁ U) (c : Γ(X,⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom (p.appLE U ⊤ hU (X.presheaf.map U.leTop.op c)) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom (p.appTop c) := by
  let hT : (⊤ : (Spec (CommRingCat.of K)).Opens)≤p⁻¹ᵁ (⊤ : X.Opens) := le_rfl
  have hMap : X.presheaf.map U.leTop.op ≫ p.appLE U ⊤ hU = p.appLE ⊤ ⊤ hT :=
    p.map_appLE hU U.leTop.op
  have hTop : p.appLE ⊤ ⊤ hT = p.appTop := Scheme.Hom.appLE_eq_app (U := (⊤ : X.Opens)) p
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    (ConcreteCategory.congr_hom (hMap.trans hTop) c)
end EPI.ActualAffineRefinementCoefficientNaturality
