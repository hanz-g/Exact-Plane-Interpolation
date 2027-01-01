import Mathlib.RingTheory.MvPolynomial.Ideal

/-! Independent denominator clearing for two different actual homogeneous
coordinates. It uses support, not primality in a coefficient domain, and
therefore applies over the square-zero base. -/
namespace EPIPaperI.CriticalProjectiveCoordinatePowerDivisibility
open MvPolynomial

set_option autoImplicit false

variable {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]

omit [DecidableEq σ] in
theorem coordinate_power_dvd_iff_support (i : σ) (a : ℕ) (F : MvPolynomial σ R) :
    (X i) ^ a ∣ F ↔ ∀ d ∈ F.support, a ≤ d i := by
  have hSet :
      ((fun s : σ →₀ ℕ ↦ monomial s (1 : R)) '' {Finsupp.single i a}) =
        ({(X i) ^ a} : Set (MvPolynomial σ R)) := by
    rw [Set.image_singleton, X_pow_eq_monomial]
  rw [← Ideal.mem_span_singleton, ← hSet, mem_ideal_span_monomial_image]
  simp only [Set.mem_singleton_iff, exists_eq_left, Finsupp.single_le_iff]

omit [DecidableEq σ] in
theorem coordinate_power_dvd_other_pow_mul
    {i j : σ} (hij : i ≠ j) (a b : ℕ) (F : MvPolynomial σ R)
    (h : (X i) ^ a ∣ (X j) ^ b * F) : (X i) ^ a ∣ F := by
  apply (coordinate_power_dvd_iff_support i a F).mpr
  intro d hd
  have hs : Finsupp.single j b + d ∈ ((X j) ^ b * F).support := by
    apply mem_support_iff.mpr
    rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp hd
  have hu := (coordinate_power_dvd_iff_support i a ((X j) ^ b * F)).mp h _ hs
  simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, zero_add] using hu

end EPIPaperI.CriticalProjectiveCoordinatePowerDivisibility
