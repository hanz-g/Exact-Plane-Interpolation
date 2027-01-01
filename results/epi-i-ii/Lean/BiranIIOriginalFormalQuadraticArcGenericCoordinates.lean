import BiranIIQuadraticArcAlgebraicIndependence
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.RingTheory.PowerSeries.Substitution

/-! The literal power-series branch selected through the original residue
sends the same actual generic coordinates of a quadratic graph to an
algebraically independent family over the coefficients of the first-order
direction. The parameter image is the original formal X, not a new variable. -/
namespace BiranII.OriginalFormalQuadraticArcGenericCoordinates
set_option autoImplicit false
noncomputable section
universe u v z
variable {k₀ : Type u} {k : Type v} [Field k₀] [Field k] [Algebra k₀ k]
variable {R : Type v} [CommRing R] {ι : Type z}
local notation "A" => PowerSeries k
local notation "L" => FractionRing A

theorem actual_original_formal_fraction_parameter_transcendental :
    Transcendental k (algebraMap A L (PowerSeries.X : A)) := by
  let f : A →ₐ[k] L := IsScalarTower.toAlgHom k A L
  change Transcendental k (f (PowerSeries.X : A))
  rw [transcendental_iff_injective, Polynomial.aeval_algHom]
  have h : Transcendental k (PowerSeries.X : A) :=
    PowerSeries.transcendental_of_constantCoeff_eq_zero PowerSeries.constantCoeff_X PowerSeries.X_ne_zero
  exact (IsFractionRing.injective A L).comp (transcendental_iff_injective.mp h)

theorem actual_original_formal_quadratic_arc_generic_coordinates_algebraicIndependent
    (β : Polynomial k →+* R) (g : R →+* A)
    (hg : g.comp β = Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X)
    (q : ι → k₀) (b : ι → k) (x : ι → R)
    (hb : AlgebraicIndependent k₀ b)
    (hGraph : ∀ i, x i = β Polynomial.X *
      (β (Polynomial.C (algebraMap k₀ k (q i))) + β Polynomial.X * β (Polynomial.C (b i)))) :
    AlgebraicIndependent k₀ (fun i => algebraMap A L (g (x i))) := by
  let τ : L := algebraMap A L (PowerSeries.X : A)
  have hgt : algebraMap A L (g (β Polynomial.X)) = τ := by
    have h : g (β Polynomial.X) = (PowerSeries.X : A) :=
      (DFunLike.congr_fun hg Polynomial.X).trans (Polynomial.eval₂_X _ _)
    rw [h]
  have hgc (c : k) : algebraMap A L (g (β (Polynomial.C c))) = algebraMap k L c := by
    have h : g (β (Polynomial.C c)) = PowerSeries.C c :=
      (DFunLike.congr_fun hg (Polynomial.C c)).trans (Polynomial.eval₂_C _ _)
    rw [h, PowerSeries.C_eq_algebraMap]
    exact (IsScalarTower.algebraMap_apply k A L c).symm
  have heq : (fun i => algebraMap A L (g (x i))) =
      (fun i => τ * algebraMap k₀ L (q i) + τ^2 * algebraMap k L (b i)) := by
    funext i
    rw [hGraph i]
    simp only [map_mul, map_add, hgt, hgc]
    rw [mul_add, ← mul_assoc, ← pow_two, ← IsScalarTower.algebraMap_apply k₀ k L]
  rw [heq]
  exact BiranII.QuadraticArcAlgebraicIndependence.quadratic_arc_coordinates_algebraicIndependent
    q b τ hb actual_original_formal_fraction_parameter_transcendental

end
end BiranII.OriginalFormalQuadraticArcGenericCoordinates
