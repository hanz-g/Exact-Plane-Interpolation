import TauCeti.AlgebraicGeometry.Scheme.Opens
import EPIActualAffineOpenSpecRingRead

/-! Actual affine chart ring comparison along an actual smaller-open
restriction. Both maps have their exact original Spec arrows, and
naturality of Scheme.ΓSpecIso determines the actual readback.
No new coordinate isomorphism is selected. -/
noncomputable section
namespace EPI.ActualAffineOpenSpecRingRead
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_affine_Spec_read_restrict_of_cartesian_arrows
    {A B : CommRingCat.{u}} {X : Scheme.{u}}
    (a : Spec A ⟶ X) [IsOpenImmersion a] (d : Spec B ⟶ X) [IsOpenImmersion d]
    (V T : X.Opens) (hTV : T ≤ V)
    (ha : a.opensRange = V) (hd : d.opensRange = T)
    (haTop : (⊤ : (Spec A).Opens) ≤ a ⁻¹ᵁ V)
    (hdTop : (⊤ : (Spec B).Opens) ≤ d ⁻¹ᵁ T)
    (k : A ⟶ B) (hk : Spec.map k ≫ a = d) (z : Γ(X,V)) :
    actualAffineOpenSpecRead d T hd hdTop (X.presheaf.map (homOfLE hTV).op z) =
      k.hom (actualAffineOpenSpecRead a V ha haTop z) := by
  let g := Spec.map k
  let hT : (⊤ : (Spec B).Opens) ≤ g ⁻¹ᵁ ⊤ := g.preimage_top.ge
  let hV := hT.trans (g.preimage_mono haTop)
  have hR : X.presheaf.map (homOfLE hTV).op ≫ d.appLE T ⊤ hdTop =
      d.appLE V ⊤ (hdTop.trans (d.preimage_mono hTV)) :=
    d.map_appLE hdTop (homOfLE hTV).op
  have hComp : a.appLE V ⊤ haTop ≫ g.appLE ⊤ ⊤ hT =
      (g ≫ a).appLE V ⊤ hV :=
    Scheme.Hom.appLE_comp_appLE g a V ⊤ ⊤ haTop hT
  have hG : g.appLE ⊤ ⊤ hT = g.appTop := g.appLE_eq_app
  have hMap : X.presheaf.map (homOfLE hTV).op ≫ d.appLE T ⊤ hdTop =
      a.appLE V ⊤ haTop ≫ g.appTop :=
    hR.trans ((Scheme.Hom.congr_appLE _ hk V ⊤ hV (hdTop.trans (d.preimage_mono hTV))).symm.trans
      (hComp.symm.trans (congrArg (fun f => a.appLE V ⊤ haTop ≫ f) hG)))
  have hRead := ConcreteCategory.congr_hom hMap z
  exact (actual_affine_open_Spec_read_apply d T hd hdTop
    (X.presheaf.map (homOfLE hTV).op z)).trans
      ((congrArg (Scheme.ΓSpecIso B).hom hRead).trans
        ((ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality k) (a.appLE V ⊤ haTop z)).trans
          (congrArg k.hom (actual_affine_open_Spec_read_apply a V ha haTop z).symm)))

end EPI.ActualAffineOpenSpecRingRead
