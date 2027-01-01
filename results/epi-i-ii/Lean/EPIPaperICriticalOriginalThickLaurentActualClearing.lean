import EPIPaperICriticalOriginalRelativeThickLaurentActualTransition
import EPIPaperICriticalLaurentClearedSupport
import EPIPaperICriticalOriginalThickRatioLocalizationInjective

/-! A denominator-clearing equation which comes from the genuine right
restriction of a compatible pair on the original weighted closed scheme.
The only denominator cleared is the transverse ratio, never the axis or t. -/
namespace EPIPaperI.CriticalOriginalThickLaurentActualClearing
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalRelativeActualThickLaurentScheme
open EPIPaperI.CriticalOriginalRelativeThickLaurentActualTransition
open EPIPaperI.CriticalOriginalThickLaurentLeftMap
open EPIPaperI.CriticalLaurentClearedSupport
open EPIPaperI.CriticalOriginalThickRatioLocalizationInjective
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev originalLaurentAlgebra (k : Type u) [Field k] (m : ℕ) :
    originalThickCutPolynomialRing k m →+* originalThickLaurentRing k m :=
  (originalThickLaurentCoeffMap k m).hom

private theorem original_monomial_two (d : Fin 2 →₀ ℕ) (c : Base k) :
    monomial d c = C c * ((X (0 : Fin 2)) ^ d 0 * (X (1 : Fin 2)) ^ d 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]

private theorem clear_inverse_powers {R : Type u} [CommRing R] (z zi : R) (h : z * zi = 1)
    (s v : ℕ) (hv : v ≤ s) :
    z ^ s * zi ^ v = z ^ (s - v) := by
  calc
    _ = z ^ (s - v) * ((z * zi) ^ v) := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hv]
    _ = _ := by rw [h, one_pow, mul_one]

theorem original_thick_laurent_right_monomial_clears (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2)
    (B : ℕ) (d : Fin 2 →₀ ℕ) (c : Base k) (hd : d 1 ≤ B) :
    originalLaurentAlgebra k (n i) (thickRatioClass k (n i)) ^ B *
        (originalThickLaurentRightReadback p hp n i a).hom
          (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (monomial d c)) =
      originalLaurentAlgebra k (n i)
        (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (monomial (oppositeClearedIndex B d) c)) := by
  let I := (exceptionalModelIdeal k) ^ n i
  let Q := originalThickCutPolynomialRing k (n i)
  let L := originalThickLaurentRing k (n i)
  let q : Plane k →+* Q := Ideal.Quotient.mk I
  let left : Q →+* L := originalLaurentAlgebra k (n i)
  let right : Q →+* L := (originalThickLaurentRightReadback p hp n i a).hom
  let x := left (q (X (0 : Fin 2)))
  let z := left (q (X (1 : Fin 2)))
  let zi : L := IsLocalization.Away.invSelf (S := L) (q (X (1 : Fin 2)))
  let rightPoly := right.comp q
  let leftPoly := left.comp q
  have hz : z * zi = 1 := original_away_coefficient_mul_inverse Q (q (X (1 : Fin 2)))
  have h₀ : rightPoly (X (0 : Fin 2)) = x * z := by
    have h := original_thick_laurent_right_axis p hp n i a
    change rightPoly (X (0 : Fin 2)) = left (q (X (0 : Fin 2) * X (1 : Fin 2))) at h
    rw [map_mul, map_mul] at h
    exact h
  have h₁ : rightPoly (X (1 : Fin 2)) = zi :=
    original_thick_laurent_right_ratio p hp n i a
  have hc : rightPoly (C c) = leftPoly (C c) := original_thick_laurent_right_DVR p hp n i a c
  have hright : rightPoly (monomial d c) = leftPoly (C c) * ((x * z) ^ d 0 * zi ^ d 1) := by
    simp only [original_monomial_two, map_mul, map_pow, h₀, h₁, hc]
  have hleft : leftPoly (monomial (oppositeClearedIndex B d) c) =
      leftPoly (C c) * (x ^ d 0 * z ^ (B + d 0 - d 1)) := by
    rw [original_monomial_two, map_mul, map_mul, map_pow, map_pow]
    change leftPoly (C c) * (x ^ (oppositeClearedIndex B d) 0 * z ^ (oppositeClearedIndex B d) 1) = _
    simp [oppositeClearedIndex, Finsupp.add_apply]
  change z ^ B * rightPoly (monomial d c) = leftPoly (monomial (oppositeClearedIndex B d) c)
  rw [hright, hleft, mul_pow]
  have hpow := clear_inverse_powers z zi hz (B + d 0) (d 1) (Nat.le_trans hd (Nat.le_add_right B (d 0)))
  calc
    _ = leftPoly (C c) * (x ^ d 0 * (z ^ (B + d 0) * zi ^ d 1)) := by
      rw [pow_add, mul_left_comm (z ^ B) (leftPoly (C c)),
        mul_assoc (x ^ d 0) (z ^ d 0) (zi ^ d 1),
        mul_left_comm (z ^ B) (x ^ d 0), mul_assoc (z ^ B) (z ^ d 0) (zi ^ d 1)]
    _ = _ := by rw [hpow]

theorem original_thick_laurent_compatibility_clears (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2)
    (B : ℕ) (P F : Plane k) (hB : ∀ d ∈ F.support, d 1 ≤ B)
    (h : originalLaurentAlgebra k (n i) (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) P) =
      (originalThickLaurentRightReadback p hp n i a).hom (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) F)) :
    Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (X (1 : Fin 2) ^ B * P) =
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (oppositeClearedPolynomial B F) := by
  classical
  let I := (exceptionalModelIdeal k) ^ n i
  let q := Ideal.Quotient.mk I
  let left := originalLaurentAlgebra k (n i)
  let right := (originalThickLaurentRightReadback p hp n i a).hom
  let z := left (thickRatioClass k (n i))
  apply original_thick_ratio_localization_injective (k := k) (n i)
  change left (q (X (1 : Fin 2) ^ B * P)) = left (q (oppositeClearedPolynomial B F))
  calc
    _ = z ^ B * right (q F) := by
      rw [map_mul, map_mul, map_pow, map_pow]
      change z ^ B * left (q P) = _
      rw [h]
    _ = ∑ d ∈ F.support, z ^ B * right (q (monomial d (F.coeff d))) := by
      rw [← Finset.mul_sum, ← map_sum, ← map_sum, support_sum_monomial_coeff]
    _ = ∑ d ∈ F.support, left (q (monomial (oppositeClearedIndex B d) (F.coeff d))) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact original_thick_laurent_right_monomial_clears p hp n i a B d _ (hB d hd)
    _ = _ := by rw [← map_sum, ← map_sum]; rfl

end
end EPIPaperI.CriticalOriginalThickLaurentActualClearing
