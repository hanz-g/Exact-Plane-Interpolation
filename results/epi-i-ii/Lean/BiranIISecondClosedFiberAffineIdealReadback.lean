import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The selected affine-coordinate readback needed for the original
second-center cut. Only the pinned already loaded OfIdealTop module is used. -/
namespace BiranII.SecondClosedFiberAffineIdealReadback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem ideal_restrict_to_affine_open {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    I.comap U.val.ι = ofIdealTop ((I.ideal U).map U.val.topIso.inv.hom) := by
  let hU : IsAffineOpen U.val := U.property
  let _ : IsAffine U.val.toScheme := hU
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [ideal_comap_of_isOpenImmersion]
  rw [Scheme.Opens.ι_appIso]
  change (I.ideal ⟨U.val.ι ''ᵁ ⊤, _⟩).comap (RingHom.id _) = _
  rw [Ideal.comap_id]
  simp only [ofIdealTop_ideal, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
    CommRingCat.hom_id, Ideal.map_id]
  exact (I.map_ideal (U := ⟨U.val.ι ''ᵁ ⊤, _⟩) (V := U) U.val.ι_image_top.le).symm

private theorem ideal_pullback_from_affine_open {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) :
    I.comap hU.fromSpec =
      ofIdealTop ((I.ideal ⟨U, hU⟩).map (Scheme.ΓSpecIso Γ(X, U)).inv.hom) := by
  rw [← hU.isoSpec_inv_ι, comap_comp, ideal_restrict_to_affine_open I ⟨U, hU⟩, comap_ofIdealTop,
    Ideal.map_map, ← CommRingCat.hom_comp, IsAffineOpen.isoSpec_inv_appTop,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem actual_affine_ideal_coeff_pullback {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) {S : CommRingCat.{u}} (ψ : Γ(X, U) ⟶ S) :
    I.comap (Spec.map ψ ≫ hU.fromSpec) =
      ofIdealTop (((I.ideal ⟨U, hU⟩).map ψ.hom).map (Scheme.ΓSpecIso S).inv.hom) := by
  rw [comap_comp, ideal_pullback_from_affine_open I hU, comap_ofIdealTop_map_ΓSpecIso_inv]

end
end BiranII.SecondClosedFiberAffineIdealReadback
