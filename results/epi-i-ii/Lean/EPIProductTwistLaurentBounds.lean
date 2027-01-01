import Mathlib.Algebra.Polynomial.Laurent
import Lean.Elab.Tactic.Omega

/-! Elementary double chart computation for the literal Laurent
coordinate inversions in a product of projective lines. No coherent
cohomology or geometric product identification is assumed here. -/
noncomputable section
open LaurentPolynomial
open scoped Polynomial

namespace EPI.ProductTwistLaurentBounds
universe u
variable {D : Type u} [CommRing D]

private theorem coeff_toLaurent_nat (p : D[X]) (n : ℕ) :
    p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _

private theorem coeff_toLaurent_neg (p : D[X]) {n : ℤ} (hn : n < 0) :
    p.toLaurent.coeff n = 0 := by
  by_contra h
  have hm : n ∈ p.toLaurent.coeff.support := Finsupp.mem_support_iff.mpr h
  rw [LaurentPolynomial.support_coeff_toLaurent] at hm
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm
  have H : (j : ℤ) = n := hj
  omega

/-- The overlap of the two ordinary affine charts of a degree-k twist
forces every coefficient above k to vanish, also when k is negative. -/
theorem twist_coeff_zero_of_gt (p f : D[X]) (k : ℤ)
    (h : p.toLaurent = LaurentPolynomial.invert f.toLaurent * T k)
    {i : ℕ} (hi : k < (i : ℤ)) : p.coeff i = 0 := by
  have hshift : (LaurentPolynomial.invert f.toLaurent * (T k : LaurentPolynomial D)).coeff (i : ℤ) =
      f.toLaurent.coeff (k - (i : ℤ)) := by
    change (LaurentPolynomial.invert f.toLaurent * AddMonoidAlgebra.single k 1).coeff (i : ℤ) = _
    rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, LaurentPolynomial.invert_apply]
    congr 1
    omega
  exact (coeff_toLaurent_nat p i).symm.trans
    ((congrArg (fun z : LaurentPolynomial D => z.coeff (i : ℤ)) h).trans
      (hshift.trans (coeff_toLaurent_neg f (by omega))))

/-- Substitute the inverse coordinate in the inner polynomial variable. -/
def inversePolynomialCoordinate (D : Type u) [CommRing D] :
    D[X] →+* LaurentPolynomial D :=
  ((LaurentPolynomial.invert (R := D)).toRingEquiv.toRingHom).comp Polynomial.toLaurent

theorem horizontal_twist_coeff_zero_of_gt (p f : (D[X])[X]) (k : ℤ)
    (h : p.map Polynomial.toLaurent =
      f.map (inversePolynomialCoordinate D) * Polynomial.C (T k))
    {i : ℕ} (j : ℕ) (hi : k < (i : ℤ)) : (p.coeff j).coeff i = 0 := by
  have h₁ := congrArg (fun z : (LaurentPolynomial D)[X] => z.coeff j) h
  simp only [Polynomial.coeff_map, Polynomial.coeff_mul_C, inversePolynomialCoordinate,
    RingHom.comp_apply] at h₁
  exact twist_coeff_zero_of_gt (p.coeff j) (f.coeff j) k h₁ hi

/-- Keep the original order: y is inner, z is outer. The two true chart
transition equalities force the coefficient support to lie in the box. -/
theorem product_twist_coeff_zero_of_outside (p py pz : (D[X])[X]) (h q : ℕ)
    (hy : p.map Polynomial.toLaurent =
      py.map (inversePolynomialCoordinate D) * Polynomial.C (T (h : ℤ)))
    (hz : p.toLaurent = LaurentPolynomial.invert pz.toLaurent * T (q : ℤ))
    {i j : ℕ} (hij : h < i ∨ q < j) : (p.coeff j).coeff i = 0 := by
  rcases hij with hi | hj
  · exact horizontal_twist_coeff_zero_of_gt p py h hy j (by omega)
  · rw [twist_coeff_zero_of_gt p pz q hz (i := j) (by omega), Polynomial.coeff_zero]

theorem horizontal_negative_twist_polynomial_eq_zero (p f : (D[X])[X]) (k : ℤ)
    (hk : k < 0) (h : p.map Polynomial.toLaurent =
      f.map (inversePolynomialCoordinate D) * Polynomial.C (T k)) : p = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero, Polynomial.coeff_zero]
  exact horizontal_twist_coeff_zero_of_gt p f k h j (by omega)

end EPI.ProductTwistLaurentBounds
