import EPIActualAffineRefinementCoefficientNaturality
import EPIActualSpecOpenFactorCoefficient
/-! Structural base scalar read on the same genuine smaller affine
arrow. No assumption that the open itself is affine or that its
factor arrow is an isomorphism. -/
noncomputable section
namespace EPI.ActualAffineRefinementCoefficientNaturality
open AlgebraicGeometry CategoryTheory Opposite
open EPI.ActualSpecOpenFactorCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_refinement_coefficient_structural_scalar
    {X : Scheme.{u}} {K R : Type u} [CommRing K] [CommRing R]
    (p : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens)
    (g : Spec (CommRingCat.of R) ⟶ V.toScheme) (φ : K →+* R)
    (h : (g≫V.ι)≫p=Spec.map (CommRingCat.ofHom φ)) (c : K) :
    actualRefinementCoefficient V g
      (p.appLE ⊤ V le_top ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c))=φ c := by
  let b := g≫V.ι
  have hb : (⊤ : (Spec (CommRingCat.of R)).Opens)≤b⁻¹ᵁ V := by
    change (⊤ : (Spec (CommRingCat.of R)).Opens)≤(g≫V.ι)⁻¹ᵁ V
    rw [Scheme.Hom.comp_preimage,V.ι_preimage_self]
    exact le_rfl
  let EI := Scheme.ΓSpecIso (CommRingCat.of K)
  let E := Scheme.ΓSpecIso (CommRingCat.of R)
  let z := EI.inv c
  have hFact : g≫V.ι=Spec.map (𝟙 (CommRingCat.of R))≫b := by
    rw [Spec.map_id,Category.id_comp]
  have hBase := actual_Spec_open_factor_coefficient V b (𝟙 (CommRingCat.of R)) g hb hFact
    (p.appLE ⊤ V le_top z)
  change actualRefinementCoefficient V g (p.appLE ⊤ V le_top z)=
    E.hom (b.appLE V ⊤ hb (p.appLE ⊤ V le_top z)) at hBase
  have hComp := Scheme.Hom.appLE_comp_appLE b p ⊤ V ⊤ le_top hb
  have hTop : (b≫p).appLE ⊤ ⊤ (show (⊤ : (Spec (CommRingCat.of R)).Opens)≤(b≫p)⁻¹ᵁ (⊤ : (Spec (CommRingCat.of K)).Opens) from le_rfl) =
      (b≫p).appTop := Scheme.Hom.appLE_eq_app (U := (⊤ : (Spec (CommRingCat.of K)).Opens)) (b≫p)
  have hArrow := congrArg Scheme.Hom.appTop h
  have hNat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)) z
  exact hBase.trans ((congrArg E.hom (ConcreteCategory.congr_hom hComp z)).trans
    ((congrArg E.hom (ConcreteCategory.congr_hom hTop z)).trans
      ((congrArg E.hom (ConcreteCategory.congr_hom hArrow z)).trans
        (hNat.trans (congrArg φ (EI.inv_hom_id_apply c))))))
end EPI.ActualAffineRefinementCoefficientNaturality
