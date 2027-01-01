import EPIActualAffineRefinementCoefficientNaturality
/-! Pull an actual coefficient along a literal same-arrow factorization.
This never chooses an independent frame or alters the actual localization. -/
noncomputable section
namespace EPI.ActualAffineRefinementCoefficientNaturality
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem exists_actual_common_open_factor_of_same_arrow
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (P : X.Opens) (R U : Y.Opens) (hR : R≤U)
    (p : Z ⟶ P.toScheme) (q : Z ⟶ R.toScheme)
    (h : q≫R.ι=(p≫P.ι)≫f) :
    ∃ g : Z ⟶ (P ⊓ f⁻¹ᵁ U).toScheme,
      g≫(P ⊓ f⁻¹ᵁ U).ι=p≫P.ι := by
  let V := P ⊓ f⁻¹ᵁ U
  let a := p≫P.ι
  have ha : Set.range a ⊆ Set.range V.ι := by
    rintro _ ⟨z,rfl⟩
    have hp : P.ι (p z) ∈ P := (p z).property
    have hq : R.ι (q z) ∈ U := hR (q z).property
    have hz : R.ι (q z)=f (P.ι (p z)) :=
      congrArg (fun b : Z ⟶ Y => b z) h
    exact ⟨⟨a z,⟨hp,(Scheme.Hom.mem_preimage f).mpr (hz ▸ hq)⟩⟩,rfl⟩
  exact ⟨IsOpenImmersion.lift V.ι a ha,IsOpenImmersion.lift_fac _ _ _⟩

private theorem actual_refinement_coefficient_appLE
    {X : Scheme.{u}} {R : Type u} [CommRing R]
    (U : X.Opens) (g : Spec (CommRingCat.of R) ⟶ U.toScheme)
    (h : (⊤ : (Spec (CommRingCat.of R)).Opens)≤(g≫U.ι)⁻¹ᵁ U)
    (c : Γ(X,U)) :
    actualRefinementCoefficient U g c =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom ((g≫U.ι).appLE U ⊤ h c) := by
  let hi : (⊤ : U.toScheme.Opens)≤U.ι⁻¹ᵁ U := U.ι_preimage_self.ge
  let hg : (⊤ : (Spec (CommRingCat.of R)).Opens)≤g⁻¹ᵁ (⊤ : U.toScheme.Opens) := le_rfl
  have hU : U.topIso.inv=U.ι.appLE U ⊤ hi := by
    rw [Scheme.Opens.ι_appLE]
    change X.presheaf.map (eqToHom U.ι_image_top).op = _
    exact congrArg X.presheaf.map (Subsingleton.elim _ _)
  have hG : g.appLE ⊤ ⊤ hg=g.appTop :=
    Scheme.Hom.appLE_eq_app (U := (⊤ : U.toScheme.Opens)) g
  have hL := Scheme.Hom.appLE_comp_appLE g U.ι U ⊤ ⊤ hi hg
  have hEq : U.topIso.inv≫g.appTop=(g≫U.ι).appLE U ⊤ h :=
    (congrArg (U.topIso.inv≫·) hG.symm).trans
      ((congrArg (·≫g.appLE ⊤ ⊤ hg) hU).trans hL)
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom (ConcreteCategory.congr_hom hEq c)

theorem actual_refinement_coefficient_common_open_pullback
    {X Y : Scheme.{u}} {R : Type u} [CommRing R] (f : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (hV : V≤f⁻¹ᵁ U)
    (gU : Spec (CommRingCat.of R) ⟶ U.toScheme) (gV : Spec (CommRingCat.of R) ⟶ V.toScheme)
    (h : gU≫U.ι=(gV≫V.ι)≫f) (c : Γ(Y,U)) :
    actualRefinementCoefficient U gU c =
      actualRefinementCoefficient V gV (f.appLE U V hV c) := by
  let b := gV≫V.ι
  have hb : (⊤ : (Spec (CommRingCat.of R)).Opens)≤b⁻¹ᵁ V := by
    change (⊤ : (Spec (CommRingCat.of R)).Opens)≤(gV≫V.ι)⁻¹ᵁ V
    rw [Scheme.Hom.comp_preimage,V.ι_preimage_self]
    exact le_rfl
  have hc : (⊤ : (Spec (CommRingCat.of R)).Opens)≤(b≫f)⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage]
    exact hb.trans (b.preimage_mono hV)
  have h₀ : (⊤ : (Spec (CommRingCat.of R)).Opens)≤(gU≫U.ι)⁻¹ᵁ U := by
    rw [h]
    exact hc
  have hEq := Scheme.Hom.congr_appLE _ h U ⊤ h₀ hc
  let E := Scheme.ΓSpecIso (CommRingCat.of R)
  have hComp := Scheme.Hom.appLE_comp_appLE b f U V ⊤ hV hb
  exact (actual_refinement_coefficient_appLE U gU h₀ c).trans
    ((congrArg E.hom (ConcreteCategory.congr_hom hEq c)).trans
      ((congrArg E.hom (ConcreteCategory.congr_hom hComp.symm c)).trans
        (actual_refinement_coefficient_appLE V gV hb (f.appLE U V hV c)).symm))

end EPI.ActualAffineRefinementCoefficientNaturality
