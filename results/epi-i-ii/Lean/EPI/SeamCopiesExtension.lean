import EPI.SeamCopiesSeparate

/-! Checking a morphism from a split affine equation on all its evaluation sections. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {A B : Type u} [CommRing A] [CommRing B] {n : ℕ}
variable [Algebra A B] (e : B ≃ₐ[A] (Fin n → A))
theorem ext_evaluations {Z : Scheme.{u}} {a b : SpecOf B ⟶ Z}
    (h : ∀ i, Spec.map (CommRingCat.ofHom (read e i)) ≫ a =
      Spec.map (CommRingCat.ofHom (read e i)) ≫ b) : a = b := by
  rw [← cancel_epi (split e).hom]
  apply Sigma.hom_ext
  intro i
  change sectionOf (SpecOf A) i ≫ _ ≫ _ = sectionOf (SpecOf A) i ≫ _ ≫ _
  rw [← Category.assoc,← Category.assoc,split_restrict]
  exact h i

end
end EPI.Incidence.Coble.Copies
