import EPIPaperICriticalOriginalProjectiveProductFractionCharts
import BiranIIPlaneLaurentFractionCode

/-! The original weighted projective-plane basic-open fractions have the
same finite Laurent code on restrictions, because the verified original
restriction comparison is precisely literal cross multiplication. -/
namespace BiranII.OriginalPlaneLaurentFractionRestrictions
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open EPIPaperI.CriticalOriginalProjectiveProductFractionCharts
open BiranII.PlaneLaurentFractionCode
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (k : Type u) [CommRing k]

def coordinateExponent (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 1

def actual_single_denominator (i : Fin 3) : RegularHomogeneousDenominator k 1 where
  val := X i
  mem := baseCoord_degree k i
  positive := Nat.one_pos
  regular := MvPolynomial.isRegular_X (n := i) (R := k)

theorem actual_single_denominator_pow (i : Fin 3) (N : ℕ) :
    (actual_single_denominator k i).val ^ N = monomial (N • coordinateExponent i) (1 : k) := by
  change monomial (coordinateExponent i) (1 : k) ^ N = _
  rw [monomial_pow, one_pow]

theorem actual_pair_denominator_pow (i j : Fin 3) (N : ℕ) :
    (pairDenominator k i j).val ^ N =
      monomial (N • (coordinateExponent i + coordinateExponent j)) (1 : k) := by
  change (monomial (coordinateExponent i) (1 : k) *
    monomial (coordinateExponent j) (1 : k)) ^ N = _
  rw [monomial_mul_monomial,one_mul,monomial_pow,one_pow]

theorem actual_triple_denominator_pow (i j l : Fin 3) (N : ℕ) :
    (tripleDenominator k i j l).val ^ N =
      monomial (N • ((coordinateExponent i + coordinateExponent j) + coordinateExponent l)) (1 : k) := by
  change ((monomial (coordinateExponent i) (1 : k) *
    monomial (coordinateExponent j) (1 : k)) * monomial (coordinateExponent l) (1 : k)) ^ N = _
  rw [monomial_mul_monomial,one_mul,monomial_mul_monomial,one_mul,monomial_pow,one_pow]

theorem actual_original_product_fraction_restrictions_laurent_eq_iff {d d₁ d₂ : ℕ}
    (v : RegularHomogeneousDenominator k d)
    (v₁ : RegularHomogeneousDenominator k d₁) (v₂ : RegularHomogeneousDenominator k d₂)
    (h₁ : productOpen k v ≤ productOpen k v₁) (h₂ : productOpen k v ≤ productOpen k v₂)
    {D : ℤ} {N₁ N₂ n₁ n₂ : ℕ}
    (e₁ : (n₁ : ℤ) = (N₁ * d₁ : ℕ) + D) (e₂ : (n₂ : ℤ) = (N₂ * d₂ : ℕ) + D)
    (F₁ : planeGrading k n₁) (F₂ : planeGrading k n₂)
    (m₁ m₂ : Fin 3 →₀ ℕ)
    (hm₁ : v₁.val ^ N₁ = monomial m₁ (1 : k)) (hm₂ : v₂.val ^ N₂ = monomial m₂ (1 : k)) :
    (Proj.twistingSheaf (planeGrading k) D).presheaf.map (homOfLE h₁).op
      (productFraction k v₁ e₁ F₁) =
      (Proj.twistingSheaf (planeGrading k) D).presheaf.map (homOfLE h₂).op
        (productFraction k v₂ e₂ F₂) ↔
      planeFractionLaurent m₁ F₁.val = planeFractionLaurent m₂ F₂.val := by
  rw [actual_restricted_product_fractions_eq_iff k v v₁ v₂ h₁ h₂ e₁ e₂ F₁ F₂, hm₁, hm₂]
  exact (plane_laurent_fraction_eq_iff_coeff_cross m₁ m₂ F₁.val F₂.val).symm

end
end BiranII.OriginalPlaneLaurentFractionRestrictions
