import BiranIIFirstStrictNativeReesProjInclusion

/-! Coefficient morphism of the actual strict Rees inclusion. Both
coefficient schemes are literal originals, with τ sent to zero;
the degree-zero map is not a replacement projection. -/
namespace BiranII.FirstStrictNativeReesProjection
open AlgebraicGeometry CategoryTheory Polynomial reesAlgebra
open BiranII.FirstStrictNativeReesRetraction BiranII.FirstStrictNativeReesProjInclusion
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {A : Type u} [CommRing A]
local notation "G" m:arg => (grade (originalFirstStrictPolynomialCentre m))
local notation "H" m:arg => (grade m)

theorem actual_original_first_strict_rees_degree_zero_coeff (m : Ideal A) :
    (originalFirstStrictReesSpecialize m).gradedZeroRingHom.comp (algebraMap (Polynomial A) ((G m) 0)) =
      (algebraMap A ((H m) 0)).comp (Polynomial.constantCoeff : Polynomial A →+* A) := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  change (originalFirstStrictReesSpecialize m
    (algebraMap (Polynomial A) (reesAlgebra (originalFirstStrictPolynomialCentre m)) x)).val =
      Polynomial.C (Polynomial.constantCoeff x)
  rw [original_first_strict_rees_specialize_readback]
  change Polynomial.map Polynomial.constantCoeff (Polynomial.C x) =
    Polynomial.C (Polynomial.constantCoeff x)
  rw [Polynomial.map_C]

theorem actual_original_first_strict_rees_proj_coefficient_readback (m : Ideal A) :
    originalFirstStrictReesProjInclusion m ≫ Proj.toSpecCoeff (R := Polynomial A) (G m) =
      Proj.toSpecCoeff (R := A) (H m) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff : Polynomial A →+* A)) := by
  simp only [Proj.toSpecCoeff_def,← Category.assoc]
  rw [actual_original_first_strict_rees_proj_zero_readback]
  simp only [Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,
    actual_original_first_strict_rees_degree_zero_coeff]
end
end BiranII.FirstStrictNativeReesProjection
