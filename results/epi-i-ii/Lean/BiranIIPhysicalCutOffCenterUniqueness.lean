import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! Uniqueness after comparison with the actual off-center iso of a
physical cut. The map on the total family, not just its points, is unique. -/
namespace BiranII.PhysicalCutOffCenterUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_total_arrows_over_same_off_center_point_are_equal
    {Z G F X T : Scheme.{u}} (inc : Z ⟶ G) (b : Z ⟶ F) (p : G ⟶ X) (c : F ⟶ X)
    (H : IsPullback inc b p c) (U : F.Opens) [IsIso (b ∣_ U)]
    (q : T ⟶ U.toScheme) (j₀ j₁ : T ⟶ G)
    (h₀ : j₀ ≫ p = (q ≫ U.ι) ≫ c) (h₁ : j₁ ≫ p = (q ≫ U.ι) ≫ c) :
    j₀ = j₁ := by
  let k₀ := H.lift j₀ (q ≫ U.ι) h₀
  let k₁ := H.lift j₁ (q ≫ U.ι) h₁
  have hK₀ : k₀ ≫ b = q ≫ U.ι := H.lift_snd _ _ _
  have hK₁ : k₁ ≫ b = q ≫ U.ι := H.lift_snd _ _ _
  let HO := isPullback_morphismRestrict b U
  let l₀ := HO.lift q k₀ hK₀.symm
  let l₁ := HO.lift q k₁ hK₁.symm
  have hL₀ : l₀ ≫ (b ∣_ U) = q := HO.lift_fst _ _ _
  have hL₁ : l₁ ≫ (b ∣_ U) = q := HO.lift_fst _ _ _
  have hL : l₀ = l₁ := (cancel_mono (b ∣_ U)).mp (hL₀.trans hL₁.symm)
  have hK : k₀ = k₁ :=
    (HO.lift_snd q k₀ hK₀.symm).symm.trans
      ((congrArg (· ≫ (b ⁻¹ᵁ U).ι) hL).trans (HO.lift_snd q k₁ hK₁.symm))
  exact (H.lift_fst j₀ (q ≫ U.ι) h₀).symm.trans
    ((congrArg (· ≫ inc) hK).trans (H.lift_fst j₁ (q ≫ U.ι) h₁))

end
end BiranII.PhysicalCutOffCenterUniqueness
