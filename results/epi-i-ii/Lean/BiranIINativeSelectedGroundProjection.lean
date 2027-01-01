import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The actual two selected scalar pullbacks retain their very same
chosen ground projections, even when the comparison map was constructed
through an independent Cartesian witness. -/
namespace BiranII.NativeSelectedGroundProjection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_selected_pullback_projection_over_same_ground
    {B E K S : Scheme.{u}} (b : B ⟶ E) (f : E ⟶ K)
    (a : S ⟶ K) [Mono a]
    (p : pullback (b ≫ f) a ⟶ pullback f a)
    (h : pullback.fst (b ≫ f) a ≫ b = p ≫ pullback.fst f a) :
    p ≫ pullback.snd f a = pullback.snd (b ≫ f) a := by
  apply (cancel_mono a).mp
  calc
    (p ≫ pullback.snd f a) ≫ a = p ≫ (pullback.fst f a ≫ f) := by
      rw [Category.assoc,← pullback.condition]
    _ = (pullback.fst (b ≫ f) a ≫ b) ≫ f := by
      rw [← Category.assoc,← h]
    _ = pullback.fst (b ≫ f) a ≫ (b ≫ f) := Category.assoc _ _ _
    _ = pullback.snd (b ≫ f) a ≫ a := pullback.condition

end
end BiranII.NativeSelectedGroundProjection
