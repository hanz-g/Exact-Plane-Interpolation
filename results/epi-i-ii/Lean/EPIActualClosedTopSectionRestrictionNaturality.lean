import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! The actual open-restricted pullback on top sections, after
restriction from a larger ambient open, equals the restriction of the
same actual image section. This is the exact bridge from the native
τ/row quotient read to the same included D frame of the τ pairing. -/
noncomputable section
namespace EPI.ActualAffineOpenPullbackCoefficient
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_closed_top_section_restriction_naturality
    {W X : Scheme.{u}} (f : W ⟶ X) {V H : X.Opens} (h : H≤V) (z : Γ(X,V)) :
    (morphismRestrict f H).appTop (H.topIso.inv (X.presheaf.map (homOfLE h).op z))=
      (f⁻¹ᵁ H).topIso.inv
        (W.presheaf.map (homOfLE (f.preimage_mono h)).op (f.app V z)) := by
  rw [← Scheme.Hom.resLE_eq_morphismRestrict]
  have hTop := f.resLE_appTop_topIso_inv (U := H) (V := f⁻¹ᵁ H) le_rfl
    (X.presheaf.map (homOfLE h).op z)
  have hMap : f.appLE H (f⁻¹ᵁ H) le_rfl (X.presheaf.map (homOfLE h).op z)=
      f.appLE V (f⁻¹ᵁ H) (f.preimage_mono h) z :=
    ConcreteCategory.congr_hom (f.map_appLE (show f⁻¹ᵁ H≤f⁻¹ᵁ H from le_rfl) (homOfLE h).op) z
  exact hTop.trans (congrArg (f⁻¹ᵁ H).topIso.inv.hom hMap)
end EPI.ActualAffineOpenPullbackCoefficient
