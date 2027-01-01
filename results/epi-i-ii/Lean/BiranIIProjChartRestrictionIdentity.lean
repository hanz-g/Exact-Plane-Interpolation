import BiranIIProjStructureRead

/-! Compare pullback on Γ with restriction to the basic open by the canonical affine chart ring isomorphism. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
noncomputable section
universe u
variable {C : Type u} {σ : Type*} [CommRing C] [SetLike σ C] [AddSubgroupClass σ C]
  (G : ℕ → σ) [GradedRing G] (f : C) {m : ℕ} (hf : f ∈ G m) (hm : 0 < m)

theorem projChartStructureRead_eq_restriction :
    projChartStructureRead G f hf hm =
      (((Proj G).presheaf.map (homOfLE (le_top : Proj.basicOpen G f ≤ ⊤)).op) ≫
        (Proj.basicOpenIsoAway G f hf hm).inv).hom := by
  let U := Proj.basicOpen G f
  let e := Proj.basicOpenIsoSpec G f hf hm
  let F := Scheme.ΓSpecIso (CommRingCat.of (Away G f))
  let D := Proj.basicOpenIsoAway G f hf hm
  let res : Γ(Proj G, ⊤) ⟶ Γ(Proj G, U) := (Proj G).presheaf.map (homOfLE le_top).op
  have hE : e.hom.appTop = F.hom ≫ D.hom ≫ U.topIso.inv :=
    Proj.basicOpenToSpec_app_top G f
  have hU : U.ι.appTop ≫ U.topIso.hom = res := by
    simp only [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
    rfl
  have hcomp : e.inv.appTop ≫ e.hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, Scheme.Hom.id_appTop]
  have hD : F.hom ≫ D.hom = e.hom.appTop ≫ U.topIso.hom := by
    rw [hE, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hInv : e.inv.appTop ≫ F.hom ≫ D.hom = U.topIso.hom := by
    rw [hD, ← Category.assoc, hcomp, Category.id_comp]
  have h : (Proj.awayι G f hf hm).appTop ≫ F.hom = res ≫ D.inv := by
    apply (cancel_mono D.hom).mp
    have hL : ((Proj.awayι G f hf hm).appTop ≫ F.hom) ≫ D.hom = res := by
      rw [← Proj.basicOpenIsoSpec_inv_ι, Scheme.Hom.comp_appTop]
      rw [Category.assoc, Category.assoc]
      change U.ι.appTop ≫ e.inv.appTop ≫ F.hom ≫ D.hom = res
      rw [hInv, hU]
    have hR : (res ≫ D.inv) ≫ D.hom = res := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hL.trans hR.symm
  exact congrArg CommRingCat.Hom.hom h

end
end BiranII
