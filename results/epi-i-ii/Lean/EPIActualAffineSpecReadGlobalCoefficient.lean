import EPIActualAffineOpenSpecRingRead

/-! Read the restriction of one actual globally pulled coefficient in
one actual affine Spec chart, using the literal projection square.
This thin generic naturality result keeps the original EPI large
scheme aliases out of the ring categorical equality proof. -/
noncomputable section
namespace EPI.ActualAffineOpenSpecRingRead
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_affine_Spec_read_global_pulled_coefficient
    {A B : CommRingCat.{u}} {X : Scheme.{u}}
    (a : Spec B ⟶ X) [IsOpenImmersion a] (p : X ⟶ Spec A)
    (U : X.Opens) (hU : a.opensRange=U)
    (hTop : (⊤ : (Spec B).Opens)≤a⁻¹ᵁ U)
    (k : A ⟶ B) (hk : a≫p=Spec.map k) (r : A) :
    actualAffineOpenSpecRead a U hU hTop
      (X.presheaf.map U.leTop.op (p.appTop ((Scheme.ΓSpecIso A).inv r)))=k r := by
  let σ := Scheme.ΓSpecIso B
  let s : Γ(Spec A,⊤) := (Scheme.ΓSpecIso A).inv r
  let t : Γ(X,⊤) := p.appTop s
  have hm : X.presheaf.map U.leTop.op ≫ a.appLE U ⊤ hTop=a.appTop :=
    (a.map_appLE hTop U.leTop.op).trans (a.appLE_eq_app (U := ⊤))
  have ha : a.appTop t=(a≫p).appTop s :=
    (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop a p) s).symm
  have hb : (a≫p).appTop s=(Spec.map k).appTop s :=
    congrArg (fun f : Spec B ⟶ Spec A => f.appTop s) hk
  have hNat : (Spec.map k).appTop s=σ.inv (k r) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality k) r).symm
  exact (actual_affine_open_Spec_read_apply a U hU hTop _).trans
    ((congrArg σ.hom (ConcreteCategory.congr_hom hm t)).trans
      ((congrArg σ.hom (ha.trans (hb.trans hNat))).trans (σ.inv_hom_id_apply _)))

end EPI.ActualAffineOpenSpecRingRead
