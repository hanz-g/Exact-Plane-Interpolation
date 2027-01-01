import EPICobleOppositeActualFormalSquareRoot
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! The same actual completed roots for a and -a are negatives.
They correspond to the two opposite points of the same z-fibre. -/
noncomputable section
namespace EPI.CobleOppositeActualFormalSquareRoot
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] [CharZero K]

theorem formalRoot_neg_of_nonzero (a : K) (ha : a ≠ 0) :
    formalRoot (-a) = -formalRoot a := by
  have h₀ := formalRoot_square (-a) (neg_ne_zero.mpr ha)
  rw [neg_sq,← formalRoot_square a ha] at h₀
  have hprod : (formalRoot (-a)-formalRoot a)*(formalRoot (-a)+formalRoot a) = 0 := by
    calc
      _ = (formalRoot (-a))^2-(formalRoot a)^2 := by ring
      _ = 0 := sub_eq_zero.mpr h₀
  rcases mul_eq_zero.mp hprod with h | h
  · have he : -a = a := by
      have hv := congrArg PowerSeries.constantCoeff (sub_eq_zero.mp h)
      rwa [formalRoot_constant,formalRoot_constant] at hv
    apply False.elim
    apply mul_ne_zero (two_ne_zero : (2:K) ≠ 0) ha
    calc
      (2:K)*a = a+a := two_mul a
      _ = -a+a := congrArg (fun r : K => r+a) he.symm
      _ = 0 := neg_add_cancel a
  · calc
      formalRoot (-a) = formalRoot (-a)+formalRoot a-formalRoot a := by ring
      _ = -formalRoot a := by rw [h,zero_sub]

end EPI.CobleOppositeActualFormalSquareRoot
