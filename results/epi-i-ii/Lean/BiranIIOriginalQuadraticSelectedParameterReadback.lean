import BiranIIOriginalFirstGluedRelativeGraphSection

namespace BiranII.OriginalQuadraticSelectedParameterReadback
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_quadratic_selected_parameter_readback {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] (t : R)
    (β : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of R)
    (hRead : Spec.map β =
      BiranII.OriginalFirstGluedRelativeGraphSection.originalGluedCommonParameter (k := k) t) :
    β.hom Polynomial.X = t ∧ ∀ c : k, β.hom (Polynomial.C c) = algebraMap k R c := by
  have h : β = CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k R) t) :=
    Spec.map_injective hRead
  have h' : β.hom = Polynomial.eval₂RingHom (algebraMap k R) t :=
    (congrArg (fun f : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of R => f.hom) h).trans
      (CommRingCat.hom_ofHom _)
  constructor
  · simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using
      congrArg (fun f : Polynomial k →+* R => f Polynomial.X) h'
  · intro c
    simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using
      congrArg (fun f : Polynomial k →+* R => f (Polynomial.C c)) h'

end
end BiranII.OriginalQuadraticSelectedParameterReadback
