import EPICobleOppositeSignedMatchingNormalization
import Mathlib.LinearAlgebra.Pi

/-! The signed original matching expression is literally linear in the base coefficient vector,
even in the u<0 strip. -/
noncomputable section
namespace EPI.CobleOppositeMatchingPolynomialNormalization
open Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable {K : Type u} [Field K]

def oppositeSignedMatchingPolynomialLinear (a c m φ : K) (h w : ℕ) (u₀ : ℤ) :
    (Fin (h+1) → K) →ₗ[K] K[X] :=
  ∑ j : Fin (h+1), (LinearMap.proj j).smulRight
    (Polynomial.C ((m^u₀*φ^w)⁻¹)*(1+Polynomial.C c*Polynomial.X)^(h-j.val)*
      (Polynomial.C a*(1-Polynomial.C c*Polynomial.X))^j.val)

theorem opposite_signed_matching_polynomial_linear_readback (a c m φ : K)
    (h w : ℕ) (u₀ : ℤ) (v : Fin (h+1) → K) :
    oppositeSignedMatchingPolynomialLinear a c m φ h w u₀ v =
      oppositeSignedMatchingPolynomial a c m φ h w u₀ v := by
  unfold oppositeSignedMatchingPolynomialLinear oppositeSignedMatchingPolynomial oppositeMatchingNumerator
  rw [LinearMap.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.smulRight_apply,LinearMap.proj_apply,Polynomial.smul_eq_C_mul]
  ring

end EPI.CobleOppositeMatchingPolynomialNormalization
