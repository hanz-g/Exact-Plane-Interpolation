import TauCeti.RingTheory.ReesAlgebra.Grading
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Polynomial.Coeff

/-! On the actual native Rees ring the regular named pivot stays regular.
The homogeneous numerator cross-product reads back on the literal
original coefficient ring with exactly the same degree and pivots. -/
namespace BiranII.SecondGraphNativeHomogeneousPivot
open Polynomial
open scoped nonZeroDivisors
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R]

theorem original_native_graph_homogeneous_pivot_regular
    (J : Ideal R) {a : R} (ha : a ∈ J) (ha0 : a ∈ R⁰) :
    reesAlgebra.monomialDegreeOne ha ∈ (reesAlgebra J)⁰ := by
  refine mem_nonZeroDivisors_iff_left.mpr fun w hw => Subtype.ext ?_
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro d
  have h := congrArg (fun t : reesAlgebra J => (t : R[X]).coeff (d + 1)) hw
  have hd : a * (w : R[X]).coeff d = 0 := by
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_zero, reesAlgebra.coe_monomialDegreeOne,
      Polynomial.coeff_monomial_mul, Polynomial.coeff_zero] using h
  change (w : R[X]).coeff d = (0 : R[X]).coeff d
  rw [Polynomial.coeff_zero]
  exact mem_nonZeroDivisors_iff_left.mp ha0 _ hd

theorem native_homogeneous_cross_product_coefficient
    (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J) (m l n : ℕ)
    {y z : reesAlgebra J} (hy : y ∈ reesAlgebra.grade J m)
    (hz : z ∈ reesAlgebra.grade J l)
    (h : reesAlgebra.monomialDegreeOne hb ^ l *
        (reesAlgebra.monomialDegreeOne ha ^ n * y) =
      reesAlgebra.monomialDegreeOne ha ^ m *
        (reesAlgebra.monomialDegreeOne hb ^ n * z)) :
    b ^ l * (a ^ n * (y : R[X]).coeff m) =
      a ^ m * (b ^ n * (z : R[X]).coeff l) := by
  have hy' := reesAlgebra.mem_grade_iff_monomial_coeff.mp hy
  have hz' := reesAlgebra.mem_grade_iff_monomial_coeff.mp hz
  have H := congrArg (fun t : reesAlgebra J => (t : R[X])) h
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, reesAlgebra.coe_monomialDegreeOne] at H
  rw [← hy', ← hz'] at H
  simp only [monomial_pow, one_mul, monomial_mul_monomial] at H
  have hc := congrArg (fun p : R[X] => p.coeff (l + (n + m))) H
  have hn : m + (n + l) = l + (n + m) := by omega
  simpa only [hn, Polynomial.coeff_monomial_same] using hc

end BiranII.SecondGraphNativeHomogeneousPivot
