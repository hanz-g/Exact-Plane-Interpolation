import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict

/-! The actual Cartesian chart projection and the actual two structural
maps to the outer projective factor force its image into the chosen
frame. The principal refinement is on the original selected base. -/
namespace BiranII.NativeSelectedFrameImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_selected_principal_frame_image
    {Z X Y B A X₀ P : Scheme.{u}}
    (v : Z ⟶ B) (q : B ⟶ A) (u : A ⟶ Y) (j : Z ⟶ X) (p : X ⟶ Y)
    (H : IsPullback v j (q ≫ u) p)
    (b : X ⟶ X₀) (w : X₀ ⟶ P) (r : Y ⟶ P) (hOver : b ≫ w = p ≫ r)
    (D : A.Opens) (Q : P.Opens) (hD : Set.range q ⊆ (D : Set ↥A))
    (hQ : D ≤ (u ≫ r) ⁻¹ᵁ Q) :
    Set.range ((j ≫ b) ≫ w) ⊆ Set.range Q.ι := by
  rintro _ ⟨z,rfl⟩
  rw [Scheme.Opens.range_ι]
  have hz : q (v z) ∈ D := hD ⟨v z,rfl⟩
  have h₁ : u (q (v z)) = p (j z) := by
    have h := congrArg (fun (f : Z ⟶ Y) => f z) H.w
    simpa only [Scheme.Hom.comp_apply] using h
  have h₂ : w (b (j z)) = r (p (j z)) := by
    have h := congrArg (fun (f : X ⟶ P) => f (j z)) hOver
    simpa only [Scheme.Hom.comp_apply] using h
  change w (b (j z)) ∈ Q
  rw [h₂, ← h₁]
  exact hQ hz

end
end BiranII.NativeSelectedFrameImage
