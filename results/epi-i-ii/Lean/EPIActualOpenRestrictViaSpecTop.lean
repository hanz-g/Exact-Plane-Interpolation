import TauCeti.AlgebraicGeometry.Scheme.Opens
import EPIActualAffineOpenSpecRingRead

/-! On an actual common open, the actual top section read through
any Spec arrow factoring the inclusion agrees with ordinary
restriction of the same ambient section. This is a ring-map
composition lemma, not a new geometric identification. -/
noncomputable section
namespace EPI.ActualOpenRestrictViaSpecTop
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

private theorem common_open_inclusion_appLE_eq_restriction {X : Scheme.{u}}
    (V T : X.Opens) (hT : T ≤ V) (h : (⊤ : T.toScheme.Opens) ≤ T.ι ⁻¹ᵁ V) :
    T.ι.appLE V ⊤ h = X.presheaf.map (homOfLE hT).op ≫ T.topIso.inv := by
  let W := T.ι ''ᵁ (⊤ : T.toScheme.Opens)
  let k : W ⟶ T := eqToHom T.ι_image_top
  let l : T ⟶ V := homOfLE hT
  let j : W ⟶ V := homOfLE ((T.ι_image_le ⊤).trans hT)
  have hl : T.topIso.inv = X.presheaf.map k.op := by
    rw [Scheme.Opens.topIso_inv]
    exact congrArg (fun f : W ⟶ T => X.presheaf.map f.op) (Subsingleton.elim _ _)
  have hApp : T.ι.appLE V ⊤ h = X.presheaf.map j.op :=
    (T.ι_appLE V ⊤ h).trans (congrArg (fun i : W ⟶ V => X.presheaf.map i.op)
      (Subsingleton.elim _ _))
  have hk : j = k ≫ l := Subsingleton.elim _ _
  exact hApp.trans ((congrArg (fun f : W ⟶ V => X.presheaf.map f.op) hk).trans
    ((X.presheaf.map_comp l.op k.op).trans (congrArg (fun f => X.presheaf.map l.op ≫ f) hl.symm)))

theorem actual_open_restricted_section_read_through_common_Spec
    {B : CommRingCat.{u}} {X : Scheme.{u}} (a : Spec B ⟶ X)
    (V T : X.Opens) (hT : T ≤ V)
    (u : T.toScheme ⟶ Spec B) (hu : u ≫ a = T.ι)
    (hV : (⊤ : (Spec B).Opens) ≤ a ⁻¹ᵁ V) (z : Γ(X,V)) :
    T.topIso.inv (X.presheaf.map (homOfLE hT).op z) = u.appTop (a.appLE V ⊤ hV z) := by
  have ht : (⊤ : T.toScheme.Opens) ≤ T.ι ⁻¹ᵁ V :=
    T.ι_preimage_self.ge.trans (T.ι.preimage_mono hT)
  have hs : (⊤ : T.toScheme.Opens) ≤ u ⁻¹ᵁ (⊤ : (Spec B).Opens) := u.preimage_top.ge
  have hComp : a.appLE V ⊤ hV ≫ u.appLE ⊤ ⊤ hs =
      (u ≫ a).appLE V ⊤ (hs.trans (u.preimage_mono hV)) :=
    Scheme.Hom.appLE_comp_appLE u a V ⊤ ⊤ hV hs
  have hU : u.appLE ⊤ ⊤ hs = u.appTop := u.appLE_eq_app
  have hRead : a.appLE V ⊤ hV ≫ u.appTop =
      X.presheaf.map (homOfLE hT).op ≫ T.topIso.inv :=
    (congrArg (fun f => a.appLE V ⊤ hV ≫ f) hU.symm).trans
      (hComp.trans ((Scheme.Hom.congr_appLE _ hu V ⊤ _ ht).trans
        (common_open_inclusion_appLE_eq_restriction V T hT ht)))
  exact (ConcreteCategory.congr_hom hRead z).symm

end EPI.ActualOpenRestrictViaSpecTop
