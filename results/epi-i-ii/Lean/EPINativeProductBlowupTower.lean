import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! Two successive *actual* native blowups are the blowup of the product
of their original ideals when the second centre is the full inverse image.
The canonical map is obtained from the native universal property and
the inverse by its two successive lifts. Both total exceptional ideals
are retained literally. No disjointness or new geometric model is needed. -/
namespace EPI.NativeProductBlowupTower
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti
universe u

theorem actual_native_product_blowup_tower
    {X : Scheme.{u}} (I J : X.IdealSheafData) :
    let K := J.comap I.blowupToBase
    ∃ e : K.blowup ≅ (I * J).blowup,
      e.hom ≫ (I * J).blowupToBase = K.blowupToBase ≫ I.blowupToBase ∧
      (I.comap (I * J).blowupToBase).comap e.hom =
        (I.comap I.blowupToBase).comap K.blowupToBase ∧
      (J.comap (I * J).blowupToBase).comap e.hom = K.comap K.blowupToBase := by
  let a : I.blowup ⟶ X := I.blowupToBase
  let K : I.blowup.IdealSheafData := J.comap a
  let b : K.blowup ⟶ I.blowup := K.blowupToBase
  let p : K.blowup ⟶ X := b ≫ a
  let P : X.IdealSheafData := I * J
  let c : P.blowup ⟶ X := P.blowupToBase
  have hI : (I.comap p).IsEffectiveCartier := by
    change (I.comap (b ≫ a)).IsEffectiveCartier
    rw [comap_comp]
    exact I.isEffectiveCartier_comap_blowupToBase.comap_blowupToBase K
  have hJ : (J.comap p).IsEffectiveCartier := by
    change (J.comap (b ≫ a)).IsEffectiveCartier
    rw [comap_comp]
    exact K.isEffectiveCartier_comap_blowupToBase
  have hP : (P.comap p).IsEffectiveCartier := by
    change ((I * J).comap p).IsEffectiveCartier
    rw [comap_mul]
    exact TauCeti.isEffectiveCartier_mul hI hJ
  let f : K.blowup ⟶ P.blowup := P.blowupLift p hP
  have hf : f ≫ c = p := P.blowupLift_blowupToBase p hP
  have hprod : (I.comap c * J.comap c).IsEffectiveCartier := by
    rw [← comap_mul]
    exact P.isEffectiveCartier_comap_blowupToBase
  have hi : (I.comap c).IsEffectiveCartier := hprod.of_mul_left
  have hj : (J.comap c).IsEffectiveCartier := hprod.of_mul_right
  let r : P.blowup ⟶ I.blowup := I.blowupLift c hi
  have hr : r ≫ a = c := I.blowupLift_blowupToBase c hi
  have hk : (K.comap r).IsEffectiveCartier := by
    change ((J.comap a).comap r).IsEffectiveCartier
    rw [← comap_comp,hr]
    exact hj
  let g : P.blowup ⟶ K.blowup := K.blowupLift r hk
  have hg : g ≫ b = r := K.blowupLift_blowupToBase r hk
  have hgp : g ≫ p = c := by
    change g ≫ b ≫ a = c
    rw [← Category.assoc,hg,hr]
  have hfrBase : (f ≫ r) ≫ a = p := by
    rw [Category.assoc,hr,hf]
  have hfrCart : (I.comap ((f ≫ r) ≫ a)).IsEffectiveCartier := by
    rw [hfrBase]
    exact hI
  have hfr : f ≫ r = b := I.blowup_hom_ext hfrBase hfrCart
  have hfgBase : (f ≫ g) ≫ b = b := by
    rw [Category.assoc,hg,hfr]
  have hfgCart : (K.comap ((f ≫ g) ≫ b)).IsEffectiveCartier := by
    rw [hfgBase]
    exact K.isEffectiveCartier_comap_blowupToBase
  have hfg : f ≫ g = 𝟙 (K.blowup) :=
    K.blowup_hom_ext (hfgBase.trans (Category.id_comp b).symm) hfgCart
  have hgfBase : (g ≫ f) ≫ c = c := by
    rw [Category.assoc,hf,hgp]
  have hgfCart : (P.comap ((g ≫ f) ≫ c)).IsEffectiveCartier := by
    rw [hgfBase]
    exact P.isEffectiveCartier_comap_blowupToBase
  have hgf : g ≫ f = 𝟙 (P.blowup) :=
    P.blowup_hom_ext (hgfBase.trans (Category.id_comp c).symm) hgfCart
  let e : K.blowup ≅ P.blowup := ⟨f,g,hfg,hgf⟩
  have hFirst : (I.comap c).comap e.hom = (I.comap a).comap b := by
    change (I.comap c).comap f = (I.comap a).comap b
    rw [← comap_comp, hf]
    exact comap_comp I b a
  have hSecond : (J.comap c).comap e.hom = K.comap b := by
    change (J.comap c).comap f = (J.comap a).comap b
    rw [← comap_comp, hf]
    exact comap_comp J b a
  exact ⟨e,hf,hFirst,hSecond⟩

end
end EPI.NativeProductBlowupTower
