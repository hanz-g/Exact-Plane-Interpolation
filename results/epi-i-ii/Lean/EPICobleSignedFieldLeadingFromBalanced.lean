import EPICobleOppositeSignedMatchingNormalization

/-! Remove only the determinant power cleared on the numerator
side. The scalar is in the actual same ground field, never an
inverse in the power-series or polynomial ring. -/
noncomputable section
namespace EPI.CobleOppositeMatchingPolynomialNormalization
open Polynomial
set_option autoImplicit false
universe u
variable {K : Type u} [Field K]

theorem signed_field_leading_from_balanced (d : K) (hd : d ≠ 0) (u₀ : ℤ)
    (A B : K[X])
    (h : Polynomial.C (d^u₀.toNat)*A = Polynomial.C (d^(-u₀).toNat)*B) :
    Polynomial.C (d^u₀)*A = B := by
  have he : d^(-u₀).toNat*d^u₀ = d^u₀.toNat := by
    calc
      _ = d^(((-u₀).toNat : ℤ)+u₀) := by rw [zpow_add₀ hd,zpow_natCast]
      _ = _ := by rw [show ((-u₀).toNat : ℤ)+u₀=(u₀.toNat : ℤ) by omega,zpow_natCast]
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero _ hd))
  rw [← mul_assoc,← Polynomial.C_mul,he]
  exact h

end EPI.CobleOppositeMatchingPolynomialNormalization
