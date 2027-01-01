import EPIActualAffineOpenPullbackElementData

/-! Evaluate two already checked categorical coordinate-map equalities at
the exact fixed element. Used for original W without elaborating the
concrete dependent rings and old scalar aliases in the proof. -/
noncomputable section
namespace EPI.ActualAffineOpenPullbackCoefficient
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {A B : CommRingCat.{u}} {W X : Scheme.{u}}
variable (j : Spec A ⟶ X) [IsOpenImmersion j] (w : Spec B ⟶ W) (f : W ⟶ X) (k : A ⟶ B)

theorem ActualAffineOpenPullbackElementData.closed_eq_of_fixed_coordinate_maps
    {D : ActualAffineOpenPullbackCoordinateData j w f k} {b : A}
    (E : ActualAffineOpenPullbackElementData j w f k D b)
    (m : A ⟶ Γ(j.opensRange.toScheme,⊤))
    (n : Γ(j.opensRange.toScheme,⊤) ⟶ Γ((f ⁻¹ᵁ j.opensRange).toScheme,⊤))
    (hm : ambientTopCoefficient j = m)
    (hn : (morphismRestrict f j.opensRange).appTop = n) :
    E.closed = n (m b) := by
  have ha : E.ambient = m b := E.ambient_eq.trans (ConcreteCategory.congr_hom hm b)
  exact (E.closed_eq.trans (ConcreteCategory.congr_hom hn E.ambient)).trans (congrArg n.hom ha)

end EPI.ActualAffineOpenPullbackCoefficient
