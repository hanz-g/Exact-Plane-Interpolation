import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.Blowup.Exceptional
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier

/-! Native comparison needed by original II Prop2.1 old strict
component: its actual affine charts are Proj of the actual marked
ideal over the given coefficient ring, whereas the global original
ordinary blowup is the native ideal-sheaf blowup. This comparison
keeps the exact ΓSpecIso transport of that same coefficient ideal.
Both actual universal properties use their true exceptional Cartier
ideals, so no assumed graded equivalence or change of marking. -/
namespace BiranII.NativeAffineProjOfficialBlowupIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_affine_proj_official_blowup_iso
    (R : Type u) [CommRing R] (m : Ideal R) :
    let J : (Spec (CommRingCat.of R)).IdealSheafData :=
      ofIdealTop (m.map (Scheme.ΓSpecIso (.of R)).inv.hom)
    let P := Proj (grade m)
    let p := Proj.toSpecCoeff (grade m)
    ∃ e : P ≅ J.blowup,
      e.hom ≫ J.blowupToBase = p ∧
      e.inv ≫ p = J.blowupToBase := by
  intro J P p
  let b := J.blowupToBase
  have hp : (J.comap p).IsEffectiveCartier :=
    isEffectiveCartier_affineBlowupExceptionalIdeal m
  have hb : (J.comap b).IsEffectiveCartier := J.isEffectiveCartier_comap_blowupToBase
  let f : P ⟶ J.blowup := J.blowupLift p hp
  let g : J.blowup ⟶ P := projReesAlgebraLift m b hb
  have hf : f ≫ b = p := J.blowupLift_blowupToBase p hp
  have hg : g ≫ p = b := by
    change g ≫ Proj.toSpecCoeff (grade m) = b
    rw [toSpecCoeff_reesAlgebra]
    exact projReesAlgebraLift_toSpecZero b hb
  have hfg : (f ≫ g) ≫ p = p :=
    (Category.assoc _ _ _).trans ((congrArg (fun t => f ≫ t) hg).trans hf)
  have hgf : (g ≫ f) ≫ b = b :=
    (Category.assoc _ _ _).trans ((congrArg (fun t => g ≫ t) hf).trans hg)
  have hIdP : f ≫ g = 𝟙 P := by
    have h₁ : (f ≫ g) ≫ Proj.toSpecZero (grade m) ≫
        Spec.map (gradeZeroEquiv m).toCommRingCatIso.hom = p := by
      rw [← toSpecCoeff_reesAlgebra]
      exact hfg
    have h₂ : (𝟙 P) ≫ Proj.toSpecZero (grade m) ≫
        Spec.map (gradeZeroEquiv m).toCommRingCatIso.hom = p := by
      exact (Category.id_comp _).trans (toSpecCoeff_reesAlgebra m).symm
    exact (eq_projReesAlgebraLift hp h₁).trans ((eq_projReesAlgebraLift hp h₂).symm)
  have hIdB : g ≫ f = 𝟙 J.blowup :=
    J.blowup_hom_ext (hgf.trans (Category.id_comp _).symm) (hgf.symm ▸ hb)
  exact ⟨⟨f,g,hIdP,hIdB⟩,hf,hg⟩

end
end BiranII.NativeAffineProjOfficialBlowupIso
