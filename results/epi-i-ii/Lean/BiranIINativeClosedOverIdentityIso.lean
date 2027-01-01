import BiranIIOffSupportIdealModule

/-! A true closed subscheme whose support lies in the identity arm
of an actual blowdown pulls back isomorphically, with the original
inclusion readback. The genuine weighted ideal is a unit in the
restriction to this same closed subscheme. -/
namespace BiranII.NativeClosedOverIdentityIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_closed_over_identity_iso
    {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData)
    (W : Y.Opens) (off : W.toScheme ⟶ X)
    (H : IsPullback (𝟙 W.toScheme) off W.ι f)
    (hW : (J.support : Set ↥Y) ⊆ W) :
    ∃ (j : J.subscheme ⟶ W.toScheme) (e : (J.comap f).subscheme ≅ J.subscheme),
      j ≫ W.ι = J.subschemeι ∧
      e.hom ≫ J.subschemeι = (J.comap f).subschemeι ≫ f ∧
      (e.hom ≫ j) ≫ off = (J.comap f).subschemeι := by
  have hR : Set.range J.subschemeι ⊆ Set.range W.ι := by
    rw [J.range_subschemeι,W.range_ι]
    exact hW
  let j := IsOpenImmersion.lift W.ι J.subschemeι hR
  have hj : j ≫ W.ι = J.subschemeι := IsOpenImmersion.lift_fac _ _ _
  have H₀ : IsPullback j (𝟙 J.subscheme) (𝟙 W.toScheme) j :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id,Category.id_comp]⟩
  have HP : IsPullback (j ≫ off) (𝟙 J.subscheme) f J.subschemeι := by
    rw [← hj]
    exact H₀.paste_horiz H.flip
  let e := J.comapIso f ≪≫ HP.isoPullback.symm
  have he : e.hom ≫ (j ≫ off) = (J.comap f).subschemeι := by
    change ((J.comapIso f).hom ≫ HP.isoPullback.inv) ≫ (j ≫ off) = _
    rw [Category.assoc,HP.isoPullback_inv_fst]
    exact J.comapIso_hom_fst f
  have hcomp : (j ≫ off) ≫ f = J.subschemeι :=
    HP.w.trans (Category.id_comp _)
  refine ⟨j,e,hj,?_,(Category.assoc e.hom j off).trans he⟩
  rw [← hcomp,← Category.assoc,he]

theorem actual_native_closed_over_identity_ideal_unit
    {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData)
    (W : Y.Opens) (off : W.toScheme ⟶ X)
    (H : IsPullback (𝟙 W.toScheme) off W.ι f)
    (hW : (J.support : Set ↥Y) ⊆ W)
    (I : X.IdealSheafData) (hI : I.comap off = ⊤) :
    I.comap (J.comap f).subschemeι = ⊤ := by
  obtain ⟨j,e,_hj,_he,hOff⟩ := actual_native_closed_over_identity_iso f J W off H hW
  rw [← hOff,Scheme.IdealSheafData.comap_comp,hI,Scheme.IdealSheafData.comap_top]

end
end BiranII.NativeClosedOverIdentityIso
