import EPIPaperICriticalProjectiveCoordinatePowerDivisibility
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-! A coefficient of the centered input survives on the actual shape of
a relative marked Rees chart: its two exponents go to total degree in U
and exponent of the other coordinate in W. No cancellation between input
monomials, characteristic hypothesis, or power-series limit is used. -/
namespace EPIPaperI.CriticalOriginalReesShearHasseReflection
open MvPolynomial
open EPIPaperI.CriticalProjectiveCoordinatePowerDivisibility

set_option autoImplicit false
noncomputable section
variable {R : Type*} [CommRing R]

/-- Axis `a` goes to U; the other goes to UW. -/
def shear (a : Fin 2) : MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R :=
  eval₂Hom C (fun j => if j = a then X 0 else X 0 * X 1)

/-- Literal image of the two exponents by the marked chart substitution. -/
def shearIndex (a : Fin 2) (d : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d 0 + d 1) + Finsupp.single 1 (if a = 0 then d 1 else d 0)

theorem shearIndex_zero (a : Fin 2) (d : Fin 2 →₀ ℕ) :
    shearIndex a d 0 = d 0 + d 1 := by
  simp [shearIndex, Finsupp.add_apply]

theorem shearIndex_one (a : Fin 2) (d : Fin 2 →₀ ℕ) :
    shearIndex a d 1 = if a = 0 then d 1 else d 0 := by
  simp [shearIndex, Finsupp.add_apply]

theorem shearIndex_injective (a : Fin 2) : Function.Injective (shearIndex a) := by
  intro d e h
  have hsum := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  have hother := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
  change shearIndex a d 0 = shearIndex a e 0 at hsum
  change shearIndex a d 1 = shearIndex a e 1 at hother
  rw [shearIndex_zero, shearIndex_zero] at hsum
  rw [shearIndex_one, shearIndex_one] at hother
  ext j
  by_cases ha : a = 0
  · simp only [ite_eq_left ha] at hother
    fin_cases j
    · change d 0 = e 0
      omega
    · exact hother
  · simp only [ite_eq_right ha] at hother
    fin_cases j
    · exact hother
    · change d 1 = e 1
      omega

private theorem index_eta (d : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by
  ext i
  fin_cases i <;> simp [Finsupp.add_apply]

private theorem monomial_finTwo (d : Fin 2 →₀ ℕ) (c : R) :
    monomial d c = C c * X 0 ^ d 0 * X 1 ^ d 1 := by
  rw [C_mul_X_pow_eq_monomial, ← monomial_add_single, index_eta]

private theorem shear_monomial (a : Fin 2) (d : Fin 2 →₀ ℕ) (c : R) :
    shear a (monomial d c) = monomial (shearIndex a d) c := by
  rw [monomial_finTwo d c, monomial_finTwo (shearIndex a d) c,
    shearIndex_zero, shearIndex_one]
  simp only [shear, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X']
  fin_cases a
  · change C c * (if (0 : Fin 2) = 0 then X 0 else X 0 * X 1) ^ d 0 *
      (if (1 : Fin 2) = 0 then X 0 else X 0 * X 1) ^ d 1 =
      C c * X 0 ^ (d 0 + d 1) * X 1 ^ (if (0 : Fin 2) = 0 then d 1 else d 0)
    rw [ite_eq_left rfl, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      ite_eq_left rfl, mul_pow, pow_add]
    simp only [mul_assoc]
  · change C c * (if (0 : Fin 2) = 1 then X 0 else X 0 * X 1) ^ d 0 *
      (if (1 : Fin 2) = 1 then X 0 else X 0 * X 1) ^ d 1 =
      C c * X 0 ^ (d 0 + d 1) * X 1 ^ (if (1 : Fin 2) = 0 then d 1 else d 0)
    rw [ite_eq_right (show (0 : Fin 2) ≠ 1 by decide), ite_eq_left rfl,
      ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), mul_pow, pow_add]
    simp only [mul_assoc]
    rw [mul_comm ((X 1 : MvPolynomial (Fin 2) R) ^ d 0)
      ((X 0 : MvPolynomial (Fin 2) R) ^ d 1)]

theorem shear_coeff_image (a : Fin 2) (d : Fin 2 →₀ ℕ) (F : MvPolynomial (Fin 2) R) :
    (shear a F).coeff (shearIndex a d) = F.coeff d := by
  have hF : shear a F = ∑ b ∈ F.support, monomial (shearIndex a b) (F.coeff b) := by
    calc
      shear a F = shear a (∑ b ∈ F.support, monomial b (F.coeff b)) :=
        congrArg (shear a : MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R)
          (support_sum_monomial_coeff F).symm
      _ = _ := by simp only [map_sum, shear_monomial]
  rw [hF, coeff_sum, Finset.sum_eq_single d]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro b _ hbd
    rw [coeff_monomial, ite_eq_right (fun h => hbd (shearIndex_injective a h))]
  · intro hd
    rw [coeff_monomial, ite_eq_left rfl]
    exact notMem_support_iff.mp hd

theorem shear_power_forces_low_vanishing (a : Fin 2) (n : ℕ)
    (F : MvPolynomial (Fin 2) R) (h : (X (0 : Fin 2)) ^ n ∣ shear a F) :
    ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < n → F.coeff d = 0 := by
  intro d hd
  by_cases hz : F.coeff d = 0
  · exact hz
  · exfalso
    have hs : shearIndex a d ∈ (shear a F).support :=
      mem_support_iff.mpr (by rw [shear_coeff_image]; exact hz)
    have hn := (coordinate_power_dvd_iff_support (0 : Fin 2) n (shear a F)).mp h _ hs
    rw [shearIndex_zero] at hn
    exact (Nat.not_le_of_lt hd) hn

end
end EPIPaperI.CriticalOriginalReesShearHasseReflection
