import EPIActualAffineOpenPullbackCoordinateProjectedRead

/-! A fixed actual affine pullback chart detects containment and reads
the structural coefficient map of a projection through the very same
affine base arrow. This is a categorical map equality rather than a
large repeated element expression. -/
noncomputable section
namespace EPI.ActualAffineOpenPullbackCoefficient
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_affine_pullback_projection_containment
    {A B : CommRingCat.{u}} {W X Z : Scheme.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (w : Spec B ⟶ W) (f : W ⟶ X) (k : A ⟶ B)
    (D : ActualAffineOpenPullbackCoordinateData j w f k)
    (p : W ⟶ Z) (U : Z.Opens) (hw : (⊤ : (Spec B).Opens) ≤ (w ≫ p) ⁻¹ᵁ U) :
    f ⁻¹ᵁ j.opensRange ≤ p ⁻¹ᵁ U := by
  let V := f ⁻¹ᵁ j.opensRange
  intro x hx
  let x' : V.toScheme := ⟨x,hx⟩
  let z := D.chart.inv x'
  have h₁ : D.chart.hom z = x' :=
    (Scheme.Hom.comp_apply D.chart.inv D.chart.hom x').symm.trans
      (congrArg (fun a : V.toScheme ⟶ V.toScheme => a x') D.chart.inv_hom_id)
  have h₂ : w z = x :=
    (congrArg (fun a : Spec B ⟶ W => a z) D.chart_over.symm).trans
      ((Scheme.Hom.comp_apply D.chart.hom V.ι z).trans (congrArg V.ι h₁))
  have h₃ : (w ≫ p) z ∈ U := hw (show z ∈ (⊤ : (Spec B).Opens) from Set.mem_univ z)
  change p x ∈ U
  exact (congrArg (fun u => u ∈ U) ((Scheme.Hom.comp_apply w p z).trans (congrArg p h₂))).mp h₃

theorem actual_affine_pullback_projected_map_triangle
    {A B C : CommRingCat.{u}} {W X Z : Scheme.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (w : Spec B ⟶ W) (f : W ⟶ X) (k : A ⟶ B)
    (D : ActualAffineOpenPullbackCoordinateData j w f k)
    (p : W ⟶ Z) (e : Spec C ⟶ Z) (φ : C ⟶ B)
    (hArrow : w ≫ p = Spec.map φ ≫ e) (U : Z.Opens)
    (hA : (⊤ : (Spec C).Opens) ≤ e ⁻¹ᵁ U)
    (hV : f ⁻¹ᵁ j.opensRange ≤ p ⁻¹ᵁ U) :
    let V := f ⁻¹ᵁ j.opensRange
    p.appLE U V hV ≫ V.topIso.inv ≫ D.read j w f k =
      e.appLE U ⊤ hA ≫ (Scheme.ΓSpecIso C).hom ≫ φ := by
  let V := f ⁻¹ᵁ j.opensRange
  let q := Spec.map φ
  let hB : (⊤ : (Spec B).Opens) ≤ (q ≫ e) ⁻¹ᵁ U :=
    q.preimage_top.ge.trans (q.preimage_mono hA)
  let hW : (⊤ : (Spec B).Opens) ≤ (w ≫ p) ⁻¹ᵁ U :=
    hB.trans (congrArg (fun z : Spec B ⟶ Z => z ⁻¹ᵁ U) hArrow).ge
  ext s
  exact (actual_affine_pullback_coordinate_read_appLE j w f k D p U hV hW s).trans
    ((congrArg (Scheme.ΓSpecIso B).hom
        (ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ hArrow U ⊤ hW hB) s)).trans
      (affine_projected_coefficient_after_actual_spec_map e φ U hA hB s))

end EPI.ActualAffineOpenPullbackCoefficient
