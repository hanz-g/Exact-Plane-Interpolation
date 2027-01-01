import EPISchemeModulePushforwardCompTransportRestriction

namespace EPISchemeNativeRightTransportPreservesOne
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPISchemeModulePushforwardCompTransportRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {Z L Y X : Scheme.{u}}

/-- The right comparison, on the actual pushed-forward structure module,
preserves 1 before any top-open transportation. -/
theorem transport_comp_nativeUnit_app_one (f : Z ⟶ L) (g : L ⟶ X)
    (i : Z ⟶ Y) (π : Y ⟶ X) (h : f ≫ g = i ≫ π) (W : X.Opens) :
    let N := nativeUnit Z
    let R := (pushforwardComp f g).hom.app N ≫ (pushforwardCongr h).hom.app N ≫
      (pushforwardComp i π).inv.app N
    (R.app W).hom (1 : Γ(Z, f ⁻¹ᵁ (g ⁻¹ᵁ W))) =
      (1 : Γ(Z, i ⁻¹ᵁ (π ⁻¹ᵁ W))) := by
  let N := nativeUnit Z
  let A : Z.Opens := i ⁻¹ᵁ (π ⁻¹ᵁ W)
  let C : Z.Opens := f ⁻¹ᵁ (g ⁻¹ᵁ W)
  let R := (pushforwardComp f g).hom.app N ≫ (pushforwardCongr h).hom.app N ≫
    (pushforwardComp i π).inv.app N
  let e : A = C := (congrArg (fun t : Z ⟶ X => t ⁻¹ᵁ W) h).symm
  let r : A ⟶ C := eqToHom e
  let m : Γ(N, C) ⟶ Γ(N, A) := R.app W
  have hc : m ≫ N.presheaf.map (𝟙 A).op = N.presheaf.map r.op :=
    transport_comp_restrict f g i π h N W (𝟙 A) r
  have hm : N.presheaf.map (𝟙 A).op = 𝟙 Γ(N, A) := by
    change N.presheaf.map (𝟙 (op A)) = 𝟙 _
    exact CategoryTheory.Functor.map_id N.presheaf (op A)
  have ht := congrArg (fun a : Γ(N, A) ⟶ Γ(N, A) => m ≫ a) hm
  have hr : m = N.presheaf.map r.op := (Category.comp_id m).symm.trans (ht.symm.trans hc)
  have hv := congrArg (fun a : Γ(N, C) ⟶ Γ(N, A) =>
    a.hom (1 : Γ(Z, C))) hr
  change (R.app W).hom (1 : Γ(Z, C)) = (Z.presheaf.map r.op).hom 1 at hv
  exact hv.trans (map_one (Z.presheaf.map r.op).hom)

end
end EPISchemeNativeRightTransportPreservesOne
