import EPIActualAffineOpenPullbackCoordinateData

/-! On the exact affine pullback coordinate chart D, read any actual
projected structural section via the same original quotient arrow w.
This is not restricted to the coefficient from the ambient affine. -/
noncomputable section
namespace EPI.ActualAffineOpenPullbackCoefficient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_affine_pullback_coordinate_read_appLE
    {A B : CommRingCat.{u}} {W X Z : Scheme.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (w : Spec B ⟶ W) (f : W ⟶ X) (k : A ⟶ B)
    (D : ActualAffineOpenPullbackCoordinateData j w f k)
    (p : W ⟶ Z) (U : Z.Opens)
    (hV : f ⁻¹ᵁ j.opensRange ≤ p ⁻¹ᵁ U)
    (hW : (⊤ : (Spec B).Opens) ≤ (w ≫ p) ⁻¹ᵁ U)
    (s : Γ(Z,U)) :
    let V := f ⁻¹ᵁ j.opensRange
    D.read j w f k (V.topIso.inv (p.appLE U V hV s)) =
      (Scheme.ΓSpecIso B).hom ((w ≫ p).appLE U ⊤ hW s) := by
  let V := f ⁻¹ᵁ j.opensRange
  let e := D.chart
  let h₁ : (⊤ : (Spec B).Opens) ≤ e.hom ⁻¹ᵁ (⊤ : V.toScheme.Opens) := le_top
  let h₂ : (⊤ : (Spec B).Opens) ≤ (e.hom ≫ V.ι) ⁻¹ᵁ V :=
    h₁.trans (e.hom.preimage_mono V.ι_preimage_self.ge)
  let h₃ : (⊤ : (Spec B).Opens) ≤ ((e.hom ≫ V.ι) ≫ p) ⁻¹ᵁ U :=
    h₂.trans ((e.hom ≫ V.ι).preimage_mono hV)
  have hArrow : (e.hom ≫ V.ι) ≫ p = w ≫ p :=
    congrArg (fun t => t ≫ p) D.chart_over
  have he : V.topIso.inv ≫ e.hom.appTop = (e.hom ≫ V.ι).appLE V ⊤ h₂ := by
    have ht : e.hom.appLE ⊤ ⊤ h₁ = e.hom.appTop := e.hom.appLE_eq_app
    rw [actual_open_top_inverse_eq_inclusion_appLE V, ← ht]
    exact Scheme.Hom.appLE_comp_appLE e.hom V.ι V ⊤ ⊤ V.ι_preimage_self.ge h₁
  have hM : p.appLE U V hV ≫ V.topIso.inv ≫ e.hom.appTop = (w ≫ p).appLE U ⊤ hW := by
    rw [he]
    exact (Scheme.Hom.appLE_comp_appLE (e.hom ≫ V.ι) p U V ⊤ hV h₂).trans
      (Scheme.Hom.congr_appLE _ hArrow U ⊤ h₃ hW)
  exact congrArg (Scheme.ΓSpecIso B).hom (ConcreteCategory.congr_hom hM s)

theorem affine_projected_coefficient_after_actual_spec_map
    {A B : CommRingCat.{u}} {Z : Scheme.{u}} (e : Spec A ⟶ Z) (φ : A ⟶ B)
    (U : Z.Opens) (hA : (⊤ : (Spec A).Opens) ≤ e ⁻¹ᵁ U)
    (hB : (⊤ : (Spec B).Opens) ≤ (Spec.map φ ≫ e) ⁻¹ᵁ U) (s : Γ(Z,U)) :
    (Scheme.ΓSpecIso B).hom ((Spec.map φ ≫ e).appLE U ⊤ hB s) =
      φ ((Scheme.ΓSpecIso A).hom (e.appLE U ⊤ hA s)) := by
  let f := Spec.map φ
  let hf : (⊤ : (Spec B).Opens) ≤ f ⁻¹ᵁ (⊤ : (Spec A).Opens) := le_top
  have ht : f.appLE ⊤ ⊤ hf = f.appTop := f.appLE_eq_app
  have he : e.appLE U ⊤ hA ≫ f.appTop = (f ≫ e).appLE U ⊤ hB :=
    (congrArg (fun a => e.appLE U ⊤ hA ≫ a) ht.symm).trans
      (Scheme.Hom.appLE_comp_appLE f e U ⊤ ⊤ hA hf)
  exact (congrArg (Scheme.ΓSpecIso B).hom (ConcreteCategory.congr_hom he.symm s)).trans
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality φ) (e.appLE U ⊤ hA s))

end EPI.ActualAffineOpenPullbackCoefficient
