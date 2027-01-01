import EPIPaperICriticalOriginalProperRelativeWeightedHomogeneousNativeUnitTop

/-! Fixed-source pushforward composition and restriction transport,
kept independent of the concrete glued relative blowup's reduction. -/
namespace EPISchemeModulePushforwardCompTransportRestriction
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory Opposite
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {Z L Y X : Scheme.{u}}
theorem transport_comp_restrict (f : Z ⟶ L) (g : L ⟶ X) (i : Z ⟶ Y) (π : Y ⟶ X)
    (h : f ≫ g = i ≫ π) (N : Z.Modules) (W : X.Opens) {U : Z.Opens}
    (rA : U ⟶ i ⁻¹ᵁ (π ⁻¹ᵁ W)) (rC : U ⟶ f ⁻¹ᵁ (g ⁻¹ᵁ W)) :
    (((pushforwardComp f g).hom.app N ≫ (pushforwardCongr h).hom.app N ≫
      (pushforwardComp i π).inv.app N).app W) ≫ N.presheaf.map rA.op =
      N.presheaf.map rC.op := by
  let A : Z.Opens := i ⁻¹ᵁ (π ⁻¹ᵁ W)
  let C : Z.Opens := f ⁻¹ᵁ (g ⁻¹ᵁ W)
  let D : ((pushforward f ⋙ pushforward g).obj N) ⟶ ((pushforward i ⋙ pushforward π).obj N) :=
    (pushforwardComp f g).hom.app N ≫ (pushforwardCongr h).hom.app N ≫
      (pushforwardComp i π).inv.app N
  let e : A = C := (congrArg (fun t : Z ⟶ X => t ⁻¹ᵁ W) h).symm
  let v : A ⟶ C := eqToHom e
  have hd : D.app W = N.presheaf.map v.op := by
    change ((pushforwardComp f g).hom.app N ≫ (pushforwardCongr h).hom.app N ≫
      (pushforwardComp i π).inv.app N).app W = N.presheaf.map v.op
    simp only [Scheme.Modules.Hom.comp_app]
    let m : Γ(N, C) ⟶ Γ(N, A) := ((pushforwardCongr h).hom.app N).app W
    change (𝟙 (Γ(N, C))) ≫ m ≫ (𝟙 (Γ(N, A))) = N.presheaf.map v.op
    have hId : (𝟙 (Γ(N, C))) ≫ m ≫ (𝟙 (Γ(N, A))) = m :=
      (Category.id_comp (m ≫ 𝟙 (Γ(N, A)))).trans (Category.comp_id m)
    have hm : m = N.presheaf.map v.op := pushforwardCongr_hom_app_app (M := N) h W
    exact hId.trans hm
  have hv : rA ≫ v = rC := Subsingleton.elim _ _
  have hc : N.presheaf.map v.op ≫ N.presheaf.map rA.op = N.presheaf.map rC.op := by
    rw [← Functor.map_comp, ← op_comp, hv]
  exact (congrArg (fun q : Γ(N, C) ⟶ Γ(N, A) => q ≫ N.presheaf.map rA.op) hd).trans hc

end
end EPISchemeModulePushforwardCompTransportRestriction
