import EPIPaperIRulingFromPoints

/-! An ideal is detected by vanishing on all local-ring points with no reducedness assumption. -/
namespace EPI.Incidence.Coble.RulingPoint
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
variable {X Y Z U : Scheme.{u}} {J : U.IdealSheafData}
variable {I O L : J.blowup.IdealSheafData} {t : Tags K J n}
variable {b : X ⟶ U} {φ : X ⟶ SpecOf K} {f : Fin n → (X ⟶ J.blowup)}

set_option backward.isDefEq.respectTransparency.types false in
theorem stalk_zero {H : X.IdealSheafData} (h : ∀ x, H ≤ (X.fromSpecStalk x).ker) :
    H = ⊥ := by
  apply bot_unique
  rw [Scheme.IdealSheafData.le_def]
  intro W s hs
  change s = 0
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x hx
  let g := Spec.map (𝟙 (X.presheaf.stalk x)) ≫ X.fromSpecStalk x
  have l : H ≤ g.ker := (h x).trans (Scheme.Hom.le_ker_comp _ _)
  have v := (g.ideal_ker_le W) ((Scheme.IdealSheafData.le_def.mp l W) hs)
  change g.app W.val s = 0 at v
  have t : g (IsLocalRing.closedPoint (X.presheaf.stalk x)) ∈ W.val := by
    simp only [g,Spec.map_id,Category.id_comp,Scheme.fromSpecStalk_closedPoint]
    exact hx
  have e := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (X:=X) (x:=x)
    (𝟙 (X.presheaf.stalk x)) W.val t
  rw [Scheme.germ_stalkClosedPointTo,Category.comp_id] at e
  change X.presheaf.germ W.val x hx s = X.presheaf.germ W.val x hx 0
  rw [← e,CommRingCat.comp_apply,CommRingCat.comp_apply,v,map_zero,map_zero,map_zero]

theorem order_of_local {G H : X.IdealSheafData}
    (h : ∀ {R : Type u} [CommRing R] [IsLocalRing R] (z : SpecOf R ⟶ X),
      H ≤ z.ker → G ≤ z.ker) : G ≤ H := by
  have a : G.comap H.subschemeι = ⊥ := by
    apply stalk_zero
    intro x
    rw [← le_map_iff_comap_le,map_ker]
    apply h (R:=H.subscheme.presheaf.stalk x)
    exact H.ker_subschemeι.ge.trans (Scheme.Hom.le_ker_comp _ _)
  rw [← H.ker_subschemeι,le_ker_iff_comap_eq_bot]
  exact a

end
end EPI.Incidence.Coble.RulingPoint
