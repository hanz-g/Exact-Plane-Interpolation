import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict

/-! Put the actual affine cut chart in the open-cover indexing convention,
preserving its original structural map and Cartesian property. -/
namespace BiranII.SecondReesPhysicalCutMarkedOpenCore
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {A P F Z : Scheme.{u}} (U : F.Opens)
variable (jCut : A ⟶ F) [IsOpenImmersion jCut]
variable (hRange : Set.range jCut = (U : Set ↥F))
variable (p : P ⟶ A) (ℓ : P ⟶ Z) (b : Z ⟶ F)
variable (H : IsPullback p ℓ jCut b)

include hRange H in
theorem physical_cut_marked_chart_over_its_range :
    ∃ e : A ≅ U.toScheme,
      e.hom ≫ U.ι = jCut ∧ IsPullback (p ≫ e.hom) ℓ U.ι b := by
  let ran : Set.range jCut = Set.range U.ι := hRange.trans U.range_ι.symm
  let e : A ≅ U.toScheme := IsOpenImmersion.isoOfRangeEq jCut U.ι ran
  have he : e.hom ≫ U.ι = jCut := IsOpenImmersion.isoOfRangeEq_hom_fac jCut U.ι ran
  have hi : e.inv ≫ jCut = U.ι := IsOpenImmersion.isoOfRangeEq_inv_fac jCut U.ι ran
  refine ⟨e, he, H.of_iso' (Iso.refl P) e.symm (Iso.refl Z) (Iso.refl F) ?_ ?_ ?_ ?_⟩
  · change (𝟙 P) ≫ p = (p ≫ e.hom) ≫ e.inv
    calc
      (𝟙 P) ≫ p = p := Category.id_comp p
      _ = p ≫ (𝟙 A) := (Category.comp_id p).symm
      _ = p ≫ (e.hom ≫ e.inv) := congrArg (p ≫ ·) e.hom_inv_id.symm
      _ = (p ≫ e.hom) ≫ e.inv := (Category.assoc _ _ _).symm
  · change (𝟙 P) ≫ ℓ = ℓ ≫ 𝟙 Z
    exact (Category.id_comp ℓ).trans (Category.comp_id ℓ).symm
  · change e.inv ≫ jCut = U.ι ≫ 𝟙 F
    exact hi.trans (Category.comp_id U.ι).symm
  · change (𝟙 Z) ≫ b = b ≫ 𝟙 F
    exact (Category.id_comp b).trans (Category.comp_id b).symm

end
end BiranII.SecondReesPhysicalCutMarkedOpenCore
