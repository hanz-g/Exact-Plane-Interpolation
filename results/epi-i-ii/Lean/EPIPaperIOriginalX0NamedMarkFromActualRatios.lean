import EPIPaperIOriginalX0MarkedPointNativeReadback
import EPIPaperIOriginalOldJCoordinateReadback

/-! The values of X₁/X₀ and X₂/X₀ determine the mark. This criterion requires no prior
identification of the two markings or their ideals. -/
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0NamedMarkFromActualRatios

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalX0MarkedPointNativeReadback
open EPIPaperI.OriginalOldJCoordinateReadback

universe u
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

def originalMarkRatioValue
    (m : Spec (CommRingCat.of K) ⟶ originalPlane K)
    (hm : ⊤ ≤ m ⁻¹ᵁ originalOpen K) (j : Fin 2) : K :=
  (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
    ((m.appLE (originalOpen K) ⊤ hm).hom
      ((Proj.awayToSection (grade K) (planeX₀ K)).hom (coordinateRatio K j)))

theorem original_mark_arrow_eq_of_actual_ratio_values
    (m : Spec (CommRingCat.of K) ⟶ originalPlane K)
    (hm : ⊤ ≤ m ⁻¹ᵁ originalOpen K)
    (hK : m ≫ Proj.toSpecCoeff (grade K) = 𝟙 (Spec (CommRingCat.of K)))
    (a b : K) (ha : originalMarkRatioValue m hm 0 = a)
    (hb : originalMarkRatioValue m hm 1 = b) :
    m = originalPointX₀ a b := by
  let φ := originalMarkCoefficient m hm hK
  have hf : m = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ parameterization K :=
    (originalMarkCoefficient_factor m hm hK).symm
  have hx : φ (MvPolynomial.X (0 : Fin 2)) = a :=
    (originalMarkCoefficient_X_eq_actualPullback m hm hK 0).trans ha
  have hy : φ (MvPolynomial.X (1 : Fin 2)) = b :=
    (originalMarkCoefficient_X_eq_actualPullback m hm hK 1).trans hb
  exact original_mark_arrow_eq_of_two_coordinate_values a b m φ hf hx hy

end
end EPIPaperI.OriginalX0NamedMarkFromActualRatios
