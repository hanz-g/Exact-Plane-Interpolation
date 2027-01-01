import EPIEllipticTateLineDominantCoefficient

/-! The normalized first coefficient is independent of the marked point and the speed. Its unique dominant term is the index one. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries

variable [CharZero K] {s : ℤ}

open Finset


def tangentTerm (q : Kˣ) (j : ℤ) : K := (j : K) * tateThetaCoeff q j

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem first_moment (p q : Kˣ) (s j : ℤ) :
    moment s p (single q (-p⁻¹)).val 1 j = (s : K) * tangentTerm q j := by
  rw [moment,waveCoeff,Int.cast_mul]
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,div_one,single,neg_neg,
    ← Units.val_zpow_eq_zpow_val,mul_assoc,← Units.val_mul,← mul_zpow,inv_mul_cancel,one_zpow,
    Units.val_one,mul_one,tangentTerm]

theorem tangent_sum (hq : ‖(q : K)‖ < 1) (p : Kˣ) :
    HasSum (tangentTerm q) (coeff 1 (taylor 1 p (single q (-p⁻¹)).val)) := by
  refine (moment_sum (hq:=hq) (by decide) (single q (-p⁻¹)) p 1 1).congr_fun ?_
  intro j
  rw [first_moment,Int.cast_one,one_mul]

theorem tangent_multiple (hq : ‖(q : K)‖ < 1) (p : Kˣ) (s : ℤ) :
    coeff 1 (taylor s p (single q (-p⁻¹)).val) =
      (s : K) * coeff 1 (taylor 1 p (single q (-p⁻¹)).val) := by
  refine (moment_sum (hq:=hq) (by decide) (single q (-p⁻¹)) p s 1).unique
    (((tangent_sum hq p).mul_left (s : K)).congr_fun ?_)
  exact first_moment p q s

end
end EPI.Elliptic.TateLine
