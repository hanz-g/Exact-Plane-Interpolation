import EPICobleOppositeMatchingPolynomialNormalization
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! Original (13.3) normalization with signed u. The coefficient
P(−a)^u remains the literal integer power in K, even for u<0. -/
noncomputable section
namespace EPI.CobleOppositeMatchingPolynomialNormalization
open Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable {K : Type u} [Field K]

def oppositeSignedMatchingPolynomial (a c m φ : K) (h w : ℕ) (u₀ : ℤ)
    (v : Fin (h+1) → K) : K[X] :=
  Polynomial.C ((m^u₀*φ^w)⁻¹)*oppositeMatchingNumerator a c h v

theorem oppositeSignedMatchingPolynomial_degree_le (a c m φ : K) (h w : ℕ) (u₀ : ℤ)
    (v : Fin (h+1) → K) : (oppositeSignedMatchingPolynomial a c m φ h w u₀ v).natDegree ≤ h := by
  have hN : (oppositeMatchingNumerator a c h v).natDegree ≤ h := by
    simpa only [oppositeMatchingPolynomial,pow_zero,one_mul,inv_one,Polynomial.C_1] using
      oppositeMatchingPolynomial_degree_le a c (1:K) (1:K) h 0 0 v
  unfold oppositeSignedMatchingPolynomial
  exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C,zero_add]; exact hN)

theorem normalized_signed_matching_from_leading
    (d m φ a c : K) (hd : d ≠ 0) (hm : m ≠ 0) (hφ : φ ≠ 0)
    (h t w : ℕ) (u₀ : ℤ) (ht : (t : ℤ)+u₀=2*(h : ℤ))
    (v : Fin (h+1) → K) (A : K[X])
    (hEq : Polynomial.C ((d*m)^u₀)*A =
      Polynomial.C ((d^2)^h)*oppositeMatchingNumerator a c h v) :
    A = Polynomial.C (d^t*φ^w)*oppositeSignedMatchingPolynomial a c m φ h w u₀ v := by
  have hmφ : m^u₀*φ^w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hm) (pow_ne_zero _ hφ)
  have hdu : d^u₀*d^t = (d^2)^h := by
    calc
      _ = d^(u₀+(t : ℤ)) := by rw [zpow_add₀ hd,zpow_natCast]
      _ = d^(2*h : ℕ) := by
        rw [show u₀+(t : ℤ)=((2*h : ℕ) : ℤ) by omega,zpow_natCast]
      _ = _ := pow_mul d 2 h
  have hScalar : (d*m)^u₀*(d^t*φ^w)*(m^u₀*φ^w)⁻¹ = (d^2)^h := by
    rw [mul_zpow]
    calc
      _ = (d^u₀*d^t)*((m^u₀*φ^w)*(m^u₀*φ^w)⁻¹) := by ac_rfl
      _ = _ := by rw [hdu,mul_inv_cancel₀ hmφ,mul_one]
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (zpow_ne_zero _ (mul_ne_zero hd hm)))
  rw [hEq]
  unfold oppositeSignedMatchingPolynomial
  calc
    _ = Polynomial.C ((d^2)^h)*oppositeMatchingNumerator a c h v := rfl
    _ = Polynomial.C (((d*m)^u₀*(d^t*φ^w))*(m^u₀*φ^w)⁻¹)*oppositeMatchingNumerator a c h v := by rw [hScalar]
    _ = _ := by rw [map_mul,map_mul]; ring

end EPI.CobleOppositeMatchingPolynomialNormalization
