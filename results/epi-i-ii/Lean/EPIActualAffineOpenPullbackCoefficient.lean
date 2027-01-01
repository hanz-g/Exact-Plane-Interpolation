import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientOpenPowerTransition

/-! A literal affine chart of the inverse image of the range of a
specified affine open immersion, with its true ring map on coefficients. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open EPI.ActualOpenRangeCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualAffineOpenPullbackCoefficient
universe u

/-- Top sections of an actual open are included by the same literal
appLE arrow, not a chosen comparison of rings. -/
theorem actual_open_top_inverse_eq_inclusion_appLE {X : Scheme.{u}} (H : X.Opens) :
    H.topIso.inv = H.ι.appLE H ⊤ H.ι_preimage_self.ge := by
  let j : (H.ι ''ᵁ (⊤ : H.toScheme.Opens)) ⟶ H := homOfLE (H.ι_image_le ⊤)
  let k : (H.ι ''ᵁ (⊤ : H.toScheme.Opens)) ⟶ H := eqToHom H.ι_image_top
  have h₀ : H.ι.appLE H ⊤ H.ι_preimage_self.ge = X.presheaf.map j.op :=
    H.ι_appLE H ⊤ H.ι_preimage_self.ge
  have h₁ : H.topIso.inv = X.presheaf.map k.op := by
    rw [Scheme.Opens.topIso_inv]
    exact congrArg (fun l : (H.ι ''ᵁ (⊤ : H.toScheme.Opens)) ⟶ H => X.presheaf.map l.op)
      (Subsingleton.elim _ _)
  exact (h₀.trans ((congrArg (fun i : (H.ι ''ᵁ (⊤ : H.toScheme.Opens)) ⟶ H => X.presheaf.map i.op)
    (Subsingleton.elim j k)).trans h₁.symm)).symm

private theorem opening_chart_top_app {A : CommRingCat.{u}} {X : Scheme.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j]
    (a : Spec A ⟶ j.opensRange.toScheme) (ha : a ≫ j.opensRange.ι = j) :
    j.opensRange.topIso.inv ≫ a.appTop = (IsOpenImmersion.ΓIsoTop j).inv := by
  let H := j.opensRange
  let h₀ : (⊤ : H.toScheme.Opens) ≤ H.ι ⁻¹ᵁ H := H.ι_preimage_self.ge
  let h₁ : (⊤ : (Spec A).Opens) ≤ a ⁻¹ᵁ (⊤ : H.toScheme.Opens) := a.preimage_top.ge
  let hj : (⊤ : (Spec A).Opens) ≤ j ⁻¹ᵁ H := j.preimage_opensRange.ge
  have hApp : a.appLE ⊤ ⊤ h₁ = a.appTop := a.appLE_eq_app
  let hc := h₁.trans (a.preimage_mono h₀)
  have hC : H.ι.appLE H ⊤ h₀ ≫ a.appLE ⊤ ⊤ h₁ =
      (a ≫ H.ι).appLE H ⊤ hc :=
    Scheme.Hom.appLE_comp_appLE a H.ι H ⊤ ⊤ h₀ h₁
  exact (congrArg₂ (· ≫ ·) (actual_open_top_inverse_eq_inclusion_appLE H) hApp.symm).trans
    (hC.trans ((Scheme.Hom.congr_appLE _ ha H ⊤ hc hj).trans
       (actual_open_range_global_sections_inv j).symm))

private theorem opening_chart_actual_value {A : CommRingCat.{u}} {X : Scheme.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j]
    (a : Spec A ⟶ j.opensRange.toScheme) (ha : a ≫ j.opensRange.ι = j) (b : A) :
    (Scheme.ΓSpecIso A).hom
      (a.appTop (j.opensRange.topIso.inv ((actual_open_range_coordinate_iso j).inv b))) = b := by
  let C := actual_open_range_coordinate_iso j
  have h := ConcreteCategory.congr_hom (opening_chart_top_app j a ha) (C.inv b)
  exact (congrArg (Scheme.ΓSpecIso A).hom h).trans (C.inv_hom_id_apply b)

set_option maxRecDepth 1600 in
theorem actual_affine_open_pullback_reads_literal_ring_map
    {A B : CommRingCat.{u}} {W X : Scheme.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (w : Spec B ⟶ W) (f : W ⟶ X)
    (k : A ⟶ B) (h : IsPullback (Spec.map k) w j f) :
    ∃ e : Spec B ≅ (f ⁻¹ᵁ j.opensRange).toScheme,
      e.hom ≫ (f ⁻¹ᵁ j.opensRange).ι = w ∧ ∀ b : A,
      (Scheme.ΓSpecIso B).hom
        (e.hom.appTop ((morphismRestrict f j.opensRange).appTop
          (j.opensRange.topIso.inv ((actual_open_range_coordinate_iso j).inv b)))) = k b := by
  let H := j.opensRange
  let V := f ⁻¹ᵁ H
  have hR : Set.range j = Set.range H.ι := (Scheme.Opens.range_ι H).symm
  let E : Spec A ≅ H.toScheme := IsOpenImmersion.isoOfRangeEq j H.ι hR
  have hE : E.hom ≫ H.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac j H.ι hR
  let q := Spec.map k
  have h₀ : IsPullback (q ≫ E.hom) w H.ι f := h.of_iso (Iso.refl _) E
    (Iso.refl _) (Iso.refl _) (Category.id_comp _).symm
    ((Category.comp_id w).trans (Category.id_comp w).symm)
    ((Category.comp_id j).trans hE.symm) ((Category.comp_id f).trans (Category.id_comp f).symm)
  let h₁ := isPullback_morphismRestrict f H
  let e : Spec B ≅ V.toScheme := h₀.isoIsPullback _ _ h₁
  have he : e.hom ≫ morphismRestrict f H = q ≫ E.hom := h₀.isoIsPullback_hom_fst _ _ h₁
  refine ⟨e,h₀.isoIsPullback_hom_snd _ _ h₁,?_⟩
  intro b
  let r := H.topIso.inv ((actual_open_range_coordinate_iso j).inv b)
  have hmaps : (morphismRestrict f H).appTop ≫ e.hom.appTop = E.hom.appTop ≫ q.appTop :=
    (Scheme.Hom.comp_appTop e.hom (morphismRestrict f H)).symm.trans
      ((congrArg Scheme.Hom.appTop he).trans (Scheme.Hom.comp_appTop q E.hom))
  have hz := ConcreteCategory.congr_hom hmaps r
  exact (congrArg (Scheme.ΓSpecIso B).hom hz).trans
    ((ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality k) (E.hom.appTop r)).trans
      (congrArg k.hom (opening_chart_actual_value j E.hom hE b)))

end EPI.ActualAffineOpenPullbackCoefficient
