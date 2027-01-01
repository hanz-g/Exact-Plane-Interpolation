import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Ideal.Quotient.Basic

namespace BiranII.OriginalFirstDistinctCoordinateRegular
set_option autoImplicit false
noncomputable section
universe u w

theorem distinct_variable_regular_in_quotient
    {k : Type u} {σ : Type w} [Field k] {i j : σ} (hij : i ≠ j) :
    let A : Ideal (MvPolynomial σ k) :=
      Ideal.span ({MvPolynomial.X i} : Set (MvPolynomial σ k))
    IsLeftRegular (Ideal.Quotient.mk A (MvPolynomial.X j)) := by
  intro A
  let _ : A.IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero (R := k) i)).mpr
      (MvPolynomial.prime_X (R := k) (i := i))
  have h : Ideal.Quotient.mk A (MvPolynomial.X j) ≠ 0 := by
    intro hz
    have hm : MvPolynomial.X j ∈ A := Ideal.Quotient.eq_zero_iff_mem.mp hz
    exact hij (MvPolynomial.X_dvd_X.mp (Ideal.mem_span_singleton.mp hm))
  exact (IsRegular.of_ne_zero h).left

end
end BiranII.OriginalFirstDistinctCoordinateRegular
