import EPIActualAffineRefinementCoefficientNaturality
/-! Read the same original affine section through a genuine smaller
open carrying the literal affine map. This is the coordinate ring
read, not any independently chosen line frame. -/
noncomputable section
namespace EPI.ActualAffineRefinementCoefficientNaturality
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_refinement_coefficient_affine_common_open
    {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
    (U V : X.Opens) (hV : V≤U) (e : U.toScheme ≅ Spec (CommRingCat.of R))
    (ρ : R →+* S) (g : Spec (CommRingCat.of S) ⟶ V.toScheme)
    (h : g≫V.ι=(Spec.map (CommRingCat.ofHom ρ)≫e.inv)≫U.ι) (c : Γ(X,U)) :
    actualRefinementCoefficient V g (X.presheaf.map (homOfLE hV).op c) =
      ρ (actualRefinementCoefficient U e.inv c) := by
  have hg : g≫X.homOfLE hV=Spec.map (CommRingCat.ofHom ρ)≫e.inv := by
    apply (cancel_mono U.ι).mp
    exact (Category.assoc g (X.homOfLE hV) U.ι).trans
      ((congrArg (g≫·) (Scheme.homOfLE_ι _ _)).trans h)
  have hN := actual_refinement_coefficient_nested_open hV g c
  rw [hg] at hN
  exact hN.symm.trans (actual_refinement_coefficient_precompose_Spec_map U e.inv ρ c)
end EPI.ActualAffineRefinementCoefficientNaturality
