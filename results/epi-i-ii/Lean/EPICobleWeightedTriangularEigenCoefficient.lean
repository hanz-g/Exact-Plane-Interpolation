import EPICobleWeightedPolynomialCoefficientIdeal
import Mathlib.Algebra.Polynomial.Coeff

/-! Integral triangular change of basis in the true completed e=y−ψ
coordinate. The second eigenform is e+u with u=2ψ a unit. No division
by the completed parameter is involved. -/
noncomputable section
namespace EPI.CobleWeightedPolynomialCoefficientIdeal
open Polynomial EPIPaperI.CobleWeightedCartierLift
open scoped BigOperators
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R]

def triangularEigenExpansion (h : ℕ) (u₀ : R) (b : Fin (h+1) → R) : R[X] :=
  ∑ k : Fin (h+1), Polynomial.C (b k) *
    (Polynomial.X^k.val * (Polynomial.X + Polynomial.C u₀)^(h-k.val))

theorem triangular_eigen_summand_diagonal (h : ℕ) (u₀ : R)
    (b : Fin (h+1) → R) (j : Fin (h+1)) :
    (Polynomial.C (b j) *
      (Polynomial.X^j.val * (Polynomial.X + Polynomial.C u₀)^(h-j.val))).coeff j.val =
      b j * u₀^(h-j.val) := by
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',
    ite_eq_left le_rfl,Nat.sub_self]
  congr 1
  change Polynomial.constantCoeff ((Polynomial.X + Polynomial.C u₀)^(h-j.val)) = _
  rw [map_pow,map_add]
  change ((Polynomial.X : R[X]).coeff 0 + (Polynomial.C u₀).coeff 0)^(h-j.val) = _
  rw [Polynomial.coeff_X_zero,Polynomial.coeff_C_zero,zero_add]

theorem triangular_eigen_summand_above_zero (h : ℕ) (u₀ : R)
    (b : Fin (h+1) → R) (j k : Fin (h+1)) (hjk : j.val < k.val) :
    (Polynomial.C (b k) *
      (Polynomial.X^k.val * (Polynomial.X + Polynomial.C u₀)^(h-k.val))).coeff j.val = 0 := by
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',
    ite_eq_right (Nat.not_le.mpr hjk),mul_zero]

theorem weighted_triangular_eigen_coefficients
    (x u₀ : R) (hu : IsUnit u₀) (h t : ℕ) (b : Fin (h+1) → R) :
    triangularEigenExpansion h u₀ b ∈ weightIdeal (Polynomial.C x) Polynomial.X t ↔
      ∀ j : Fin (h+1), x^(t-2*j.val) ∣ b j := by
  constructor
  · intro hW
    have hp := (weighted_polynomial_coefficients_iff x t _).mp hW
    have hAll (j : ℕ) : ∀ hj : j < h+1, x^(t-2*j) ∣ b ⟨j,hj⟩ := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hj
        let J : Fin (h+1) := ⟨j,hj⟩
        let p : Fin (h+1) → R[X] := fun k => Polynomial.C (b k) *
          (Polynomial.X^k.val * (Polynomial.X + Polynomial.C u₀)^(h-k.val))
        have heq : (triangularEigenExpansion h u₀ b).coeff j =
            (∑ k ∈ Finset.univ.erase J, (p k).coeff j) + b J*u₀^(h-j) := by
          unfold triangularEigenExpansion
          rw [Polynomial.finsetSum_coeff]
          change (∑ k : Fin (h+1), (p k).coeff j) = _
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ J)]
          rw [show (p J).coeff j = b J*u₀^(h-j) from
            triangular_eigen_summand_diagonal h u₀ b J]
        have hd : x^(t-2*j) ∣ ∑ k ∈ Finset.univ.erase J, (p k).coeff j := by
          apply Finset.dvd_sum
          intro k hk
          have hkJ := (Finset.mem_erase.mp hk).1
          have hne : k.val ≠ j := by
            intro he
            apply hkJ
            apply Fin.ext
            exact he
          by_cases hkj : k.val < j
          · have hdiv : x^(t-2*j) ∣ x^(t-2*k.val) := pow_dvd_pow x (by omega)
            have hb : x^(t-2*j) ∣ b k := hdiv.trans (ih k.val hkj k.isLt)
            dsimp only [p]
            rw [Polynomial.coeff_C_mul]
            exact dvd_mul_of_dvd_left hb _
          · have hjk : j < k.val := by omega
            rw [show (p k).coeff j = 0 from triangular_eigen_summand_above_zero h u₀ b J k hjk]
            exact dvd_zero _
        have hs := hp j
        rw [heq] at hs
        have hprod : x^(t-2*j) ∣ b J*u₀^(h-j) := by
          simpa only [add_sub_cancel_left] using dvd_sub hs hd
        obtain ⟨r,hr⟩ := (hu.pow (h-j)).exists_right_inv
        have hh := dvd_mul_of_dvd_left hprod r
        rw [mul_assoc,hr,mul_one] at hh
        exact hh
    intro j
    exact hAll j.val j.isLt
  · intro hb
    apply (weighted_polynomial_coefficients_iff x t _).mpr
    intro j
    unfold triangularEigenExpansion
    rw [Polynomial.finsetSum_coeff]
    apply Finset.dvd_sum
    intro k _
    by_cases hk : k.val ≤ j
    · rw [Polynomial.coeff_C_mul]
      exact dvd_mul_of_dvd_left ((pow_dvd_pow x (by omega : t-2*j ≤ t-2*k.val)).trans (hb k)) _
    · rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',ite_eq_right hk,mul_zero]
      exact dvd_zero _

end EPI.CobleWeightedPolynomialCoefficientIdeal
