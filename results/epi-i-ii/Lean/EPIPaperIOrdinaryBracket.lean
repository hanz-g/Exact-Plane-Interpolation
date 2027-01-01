import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import EPIPaperIJetOrdinaryRank

/-! The formal bracket test. A section with zero value and constant ratio to a unit vanishes identically. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}


open PowerSeries

variable {f g : PowerSeries K}

theorem divided_order {m : ℕ} (h : PowerSeries.X ^ m ∣ g) :
    PowerSeries.X ^ (m-1) ∣ derivative g := by
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  rw [coeff_derivative,h (i+1) (by omega),zero_mul]

theorem vanishing_ratio [CharZero K] (u : constantCoeff f ≠ 0)
    (z : constantCoeff g = 0) (h : f * derivative g - g * derivative f = 0) : g = 0 := by
  have v := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr u)
  obtain ⟨p,rfl⟩ := (v.dvd : f ∣ g)
  have a : f^2 * derivative p = 0 := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h
    convert h using 1
    ring
  have b := (mul_eq_zero.mp a).resolve_left (pow_ne_zero 2 v.ne_zero)
  rw [map_mul] at z
  have c := (mul_eq_zero.mp z).resolve_left u
  have d : p = 0 := by
    ext n
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff,map_zero] using c
    | succ n =>
      have e := congrArg (coeff n) b
      rw [coeff_derivative,map_zero] at e
      rw [map_zero]
      exact (mul_eq_zero.mp e).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)
  rw [d,mul_zero]

end
end EPI.MovingZero
