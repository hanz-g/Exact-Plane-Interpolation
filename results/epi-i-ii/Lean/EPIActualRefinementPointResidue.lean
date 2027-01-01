import EPIActualAffineRefinementCoefficientNaturality
import EPIActualSpecOpenFactorCoefficient

/-! Evaluate a native coefficient pulled to a localized branch ring
at the real field-valued contact. The point factorization is an exact
commutative scheme square and the result is the coefficient on the
actual inverse-image open, not just equality of underlying points. -/
noncomputable section
namespace EPI.ActualAffineRefinementCoefficientNaturality
open AlgebraicGeometry CategoryTheory Opposite
open EPI.ActualSpecOpenFactorCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_refinement_coefficient_at_same_field_point
    {X Y : Scheme.{u}} {R K : Type u} [CommRing R] [Field K]
    (f : Y ⟶ X) (U : X.Opens)
    (p : Spec (CommRingCat.of K) ⟶ Y)
    (g : Spec (CommRingCat.of R) ⟶ U.toScheme) (ε : R →+* K)
    (h : (Spec.map (CommRingCat.ofHom ε) ≫ g) ≫ U.ι = p ≫ f)
    (hP : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ p ⁻¹ᵁ (f ⁻¹ᵁ U))
    (a : Γ(X,U)) :
    ε (actualRefinementCoefficient U g a) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom
        (p.appLE (f ⁻¹ᵁ U) ⊤ hP (f.app U a)) := by
  let q := Spec.map (CommRingCat.ofHom ε) ≫ g
  have hT : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ (p ≫ f) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage]
    exact hP
  have hA : q ≫ U.ι = Spec.map (𝟙 (CommRingCat.of K)) ≫ (p ≫ f) := by
    rw [Spec.map_id,Category.id_comp]
    exact h
  have hRead := actual_Spec_open_factor_coefficient U (p ≫ f) (𝟙 (CommRingCat.of K)) q hT hA a
  have hPull : actualRefinementCoefficient U q a =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((p ≫ f).appLE U ⊤ hT a) := by
    exact hRead
  have hComp := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE p f U (f ⁻¹ᵁ U) ⊤ le_rfl hP) a
  have hMap : p.appLE (f ⁻¹ᵁ U) ⊤ hP (f.app U a) = (p ≫ f).appLE U ⊤ hT a := by
    rw [← Scheme.Hom.appLE_eq_app (U := U) f]
    exact hComp
  exact (actual_refinement_coefficient_precompose_Spec_map U g ε a).symm.trans
    (hPull.trans (congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom hMap.symm))

end EPI.ActualAffineRefinementCoefficientNaturality
