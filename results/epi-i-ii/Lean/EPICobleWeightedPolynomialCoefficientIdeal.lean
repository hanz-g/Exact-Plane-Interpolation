import EPIPaperICobleWeightedCartierLift
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact weight filtration in the coefficient ring R[e]. This is the
algebra used after y=ψ+e, where ψ is the actual completed opposite root.
The weight of the coefficient parameter x is one, of e two. -/
noncomputable section
namespace EPI.CobleWeightedPolynomialCoefficientIdeal
open Polynomial EPIPaperI.CobleWeightedCartierLift
open scoped BigOperators
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R]

def weightedPolynomialCoefficientIdeal (x : R) (t : ℕ) : Ideal R[X] where
  carrier := {p | ∀ j : ℕ, x^(t-2*j) ∣ p.coeff j}
  zero_mem' := by
    intro j
    rw [Polynomial.coeff_zero]
    exact dvd_zero _
  add_mem' := by
    intro p q hp hq j
    rw [Polynomial.coeff_add]
    exact dvd_add (hp j) (hq j)
  smul_mem' := by
    intro a p hp j
    change x^(t-2*j) ∣ (a*p).coeff j
    rw [Polynomial.coeff_mul]
    apply Finset.dvd_sum
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    have hdiv : x^(t-2*j) ∣ x^(t-2*ij.2) :=
      pow_dvd_pow x (by omega)
    exact dvd_mul_of_dvd_right (hdiv.trans (hp ij.2)) _

theorem weighted_polynomial_coefficients_iff (x : R) (t : ℕ) (p : R[X]) :
    p ∈ weightIdeal (Polynomial.C x) Polynomial.X t ↔
      ∀ j : ℕ, x^(t-2*j) ∣ p.coeff j := by
  constructor
  · intro hp
    have hle : weightIdeal (Polynomial.C x) Polynomial.X t ≤
        weightedPolynomialCoefficientIdeal x t := by
      unfold weightIdeal
      apply Ideal.span_le.mpr
      rintro _ ⟨a,b,hab,rfl⟩
      intro j
      rw [← map_pow,Polynomial.coeff_C_mul_X_pow]
      split_ifs with hj
      · subst j
        exact pow_dvd_pow x (by omega)
      · exact dvd_zero _
    exact hle hp
  · intro hp
    rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_self p.natDegree)]
    apply Ideal.sum_mem
    intro j _
    obtain ⟨r,hr⟩ := hp j
    rw [hr,map_mul,map_pow]
    rw [show Polynomial.C x^(t-2*j) * Polynomial.C r * Polynomial.X^j =
      Polynomial.C r * (Polynomial.C x^(t-2*j) * Polynomial.X^j) by ring]
    exact (weightIdeal (Polynomial.C x) Polynomial.X t).mul_mem_left _
      (weight_monomial _ _ t (t-2*j) j (by omega))

end EPI.CobleWeightedPolynomialCoefficientIdeal
