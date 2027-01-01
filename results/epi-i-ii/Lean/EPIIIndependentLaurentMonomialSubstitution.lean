import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPowerSeries.Basic

/-! Actual independent monomial substitution in the formal Laurent
coefficient proof. The explicit shifts are nonnegative after clearing
each label's Laurent powers. Separate the polynomial tags from the
(independent) formal parameters in the coefficient ring. -/
namespace EPI.Polar.IndependentLaurent
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
variable {K I J D : Type*} [CommRing K]

def pushExponent {E : Type*} (g : J → E →₀ ℕ) (d : J →₀ ℕ) : E →₀ ℕ :=
  d.sum (fun j m => m • g j)

def weightedSubstitution (r : J → I →₀ ℕ) (w : J → D →₀ ℕ) :
    MvPolynomial J (MvPowerSeries D K) →ₐ[MvPowerSeries D K]
      MvPolynomial I (MvPowerSeries D K) :=
  MvPolynomial.aeval (fun j =>
    MvPolynomial.monomial (r j) (MvPowerSeries.monomial (w j) 1))

/-- The substitution of a whole independent-slot monomial is exactly one
rate monomial and one formal-parameter shift. -/
theorem weighted_monomial (r : J → I →₀ ℕ) (w : J → D →₀ ℕ)
    (d : J →₀ ℕ) (c : MvPowerSeries D K) :
    weightedSubstitution r w (MvPolynomial.monomial d c) =
      MvPolynomial.monomial (pushExponent r d)
        (MvPowerSeries.monomial (pushExponent w d) 1 * c) := by
  classical
  unfold weightedSubstitution
  rw [MvPolynomial.aeval_monomial]
  change MvPolynomial.C c *
    (∏ j ∈ d.support, (MvPolynomial.monomial (r j)
      (MvPowerSeries.monomial (w j) 1))^(d j)) =
    MvPolynomial.monomial (∑ j ∈ d.support, d j • r j)
      (MvPowerSeries.monomial (∑ j ∈ d.support, d j • w j) 1 * c)
  simp only [MvPolynomial.monomial_pow, MvPowerSeries.monomial_pow, one_pow]
  rw [← MvPolynomial.monomial_sum_prod, MvPowerSeries.prod_monomial,
    prod_const_one, MvPolynomial.C_mul_monomial, mul_comm c]

/-- Exact two-stage extraction: first the rate monomial, then the
multivariate formal-parameter coefficient. No Laurent rank or coefficient
hypothesis is used in this formula. -/
theorem nested_coefficient (P : MvPolynomial J (MvPowerSeries D K))
    (r : J → I →₀ ℕ) (w : J → D →₀ ℕ)
    (a : I →₀ ℕ) (b : D →₀ ℕ) :
    MvPowerSeries.coeff b ((weightedSubstitution r w P).coeff a) =
      ∑ d ∈ P.support,
        if pushExponent r d = a then
          if pushExponent w d ≤ b then
            MvPowerSeries.coeff (b - pushExponent w d) (P.coeff d)
          else 0
        else 0 := by
  classical
  have h := congrArg (weightedSubstitution r w) P.as_sum
  rw [map_sum] at h
  rw [h, MvPolynomial.coeff_sum, map_sum]
  apply sum_congr rfl
  intro d _
  rw [weighted_monomial, MvPolynomial.coeff_monomial]
  by_cases hr : pushExponent r d = a
  · simp [hr, MvPowerSeries.coeff_monomial_mul]
  · simp [hr]

/-- If a given term is the unique coordinatewise minimum amongst terms
with its rate exponent, the exact extremal coefficient is its simultaneous
constant coefficient. The uniqueness is supplied by the strict ordered
weights in the next lemma, not assumed as a coefficient identity. -/
theorem unique_minimum_coefficient
    (P : MvPolynomial J (MvPowerSeries D K))
    (r : J → I →₀ ℕ) (w : J → D →₀ ℕ) (s : J →₀ ℕ) (hs : s ∈ P.support)
    (hUnique : ∀ d ∈ P.support, pushExponent r d = pushExponent r s →
      pushExponent w d ≤ pushExponent w s → d = s) :
    MvPowerSeries.coeff (pushExponent w s)
      ((weightedSubstitution r w P).coeff (pushExponent r s)) =
      MvPowerSeries.constantCoeff (P.coeff s) := by
  classical
  rw [nested_coefficient]
  rw [sum_eq_single s]
  · simp
  · intro d hd hne
    by_cases hr : pushExponent r d = pushExponent r s
    · by_cases hw : pushExponent w d ≤ pushExponent w s
      · exact (hne (hUnique d hd hr hw)).elim
      · simp [hr, hw]
    · simp [hr]
  · intro hn
    exact (hn hs).elim

end
end EPI.Polar.IndependentLaurent
