import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the upstream file LICENSE.
These two proofs are the exact affine-comap portion of the pinned
TauCeti.AlgebraicGeometry.IdealSheaf.Affine source, given local EPI names
so they can be verified without the unrelated specialization imports.
-/
noncomputable section
namespace EPI.ActualIdealAffineComapThin
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}}

theorem actual_native_comap_ι_eq_ofIdealTop (I : X.IdealSheafData) (U : X.affineOpens) :
    I.comap U.val.ι = ofIdealTop ((I.ideal U).map U.val.topIso.inv.hom) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [ideal_comap_of_isOpenImmersion]
  rw [Scheme.Opens.ι_appIso]
  -- The inclusion's section isomorphism is the identity on the sections of its image.
  -- Restate its inverse ring homomorphism to remove the categorical coercions.
  change (I.ideal ⟨U.val.ι ''ᵁ ⊤, _⟩).comap (RingHom.id _) = _
  rw [Ideal.comap_id]
  simp only [ofIdealTop_ideal, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
    CommRingCat.hom_id, Ideal.map_id]
  exact (I.map_ideal (U := ⟨U.val.ι ''ᵁ ⊤, _⟩) (V := U) U.val.ι_image_top.le).symm

theorem actual_native_ideal_comap_of_le {Y : Scheme.{u}} (I : Y.IdealSheafData) (g : X ⟶ Y)
    (U : Y.affineOpens) (V : X.affineOpens) (h : V.val ≤ g ⁻¹ᵁ U.val) :
    (I.comap g).ideal V = (I.ideal U).map (g.appLE U V h).hom := by
  -- Restricted to `V`, the inverse image is the pullback along `g.resLE U V` of the restriction
  -- of `I` to `U`; read both sides on the global sections of `V`.
  have key : (I.comap g).comap V.val.ι =
      ofIdealTop (((I.ideal U).map U.val.topIso.inv.hom).map (g.resLE U V h).appTop.hom) := by
    rw [← comap_comp, ← Scheme.Hom.resLE_comp_ι g h, comap_comp, actual_native_comap_ι_eq_ofIdealTop,
      comap_ofIdealTop]
  rw [actual_native_comap_ι_eq_ofIdealTop] at key
  have h₁ := congrArg (fun J : V.val.toScheme.IdealSheafData ↦
    J.ideal ⟨⊤, isAffineOpen_top V.val.toScheme⟩) key
  simp only [ofIdealTop_ideal, homOfLE_refl, op_id, V.val.toScheme.presheaf.map_id,
    CommRingCat.hom_id, Ideal.map_id] at h₁
  have h₂ := congrArg (Ideal.map V.val.topIso.hom.hom) h₁
  simp only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
    Ideal.map_id] at h₂
  rw [h₂, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end EPI.ActualIdealAffineComapThin
