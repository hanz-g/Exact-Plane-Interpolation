import BiranIIOriginalQuadraticSelectedParameterReadback

namespace BiranII.OriginalQuadraticSelectedParameterReadback.Literal
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem literal_actual_original_quadratic_selected_parameter_readback {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] (t : R)
    (β : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of R)
    (hRead : Spec.map β =
      BiranII.OriginalFirstGluedRelativeGraphSection.originalGluedCommonParameter (k := k) t) :
    β.hom Polynomial.X = t ∧ ∀ c : k, β.hom (Polynomial.C c) = algebraMap k R c :=
  BiranII.OriginalQuadraticSelectedParameterReadback.actual_original_quadratic_selected_parameter_readback t β hRead

end
end BiranII.OriginalQuadraticSelectedParameterReadback.Literal
