import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! Narrow affine restriction of the actual Mathlib ideal sheaf.
Proof adapted from the pinned Apache-2.0 Tau Ceti contributors'
IdealSheaf/Affine.lean, without importing its unrelated stalk closure. -/
namespace EPISchemeAffineIdealImageReadback
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}}

private theorem affine_open_ideal_ofIdealTop (I : X.IdealSheafData) (U : X.affineOpens) :
    I.comap U.val.ι = ofIdealTop ((I.ideal U).map U.val.topIso.inv.hom) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso]
  change (I.ideal ⟨U.val.ι ''ᵁ ⊤, _⟩).comap (RingHom.id _) = _
  rw [Ideal.comap_id]
  simp only [ofIdealTop_ideal, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
    CommRingCat.hom_id, Ideal.map_id]
  exact (I.map_ideal (U := ⟨U.val.ι ''ᵁ ⊤, _⟩) (V := U) U.val.ι_image_top.le).symm

theorem actual_affine_ideal_comap_map_on_section_restriction
    (I : Y.IdealSheafData) (g : X ⟶ Y)
    (U : Y.affineOpens) (V : X.affineOpens) (h : V.val ≤ g ⁻¹ᵁ U.val) :
    (I.comap g).ideal V = (I.ideal U).map (g.appLE U V h).hom := by
  have key : (I.comap g).comap V.val.ι =
      ofIdealTop (((I.ideal U).map U.val.topIso.inv.hom).map (g.resLE U V h).appTop.hom) := by
    rw [← comap_comp, ← Scheme.Hom.resLE_comp_ι g h, comap_comp, affine_open_ideal_ofIdealTop,
      comap_ofIdealTop]
  rw [affine_open_ideal_ofIdealTop] at key
  have h₁ := congrArg (fun J : V.val.toScheme.IdealSheafData ↦
    J.ideal ⟨⊤, isAffineOpen_top V.val.toScheme⟩) key
  simp only [ofIdealTop_ideal, homOfLE_refl, op_id, V.val.toScheme.presheaf.map_id,
    CommRingCat.hom_id, Ideal.map_id] at h₁
  have h₂ := congrArg (Ideal.map V.val.topIso.hom.hom) h₁
  simp only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
    Ideal.map_id] at h₂
  rw [h₂, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end
end EPISchemeAffineIdealImageReadback
