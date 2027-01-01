import EPIEllipticFrameInvariance
import EPIEllipticTorusFamily
import Mathlib.RingTheory.PowerSeries.Exp

/-! Formal exponential and trace coordinates in characteristic zero. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {S : Type*} [Field S] [CharZero S] {n j k : ℕ} {N : ℤ} {r : ℕ → ℤ}
  {P : Sˣ} {ξ : S} {c : ℤ → ℤ → S}

def waveExp (S : Type*) [Field S] [CharZero S] (u : ℤ) :=
  rescale (u:S) (exp S)

theorem waveCoeff (u : ℤ) (k : ℕ) :
    coeff k (waveExp S u) = (u:S)^k / k.factorial := by
  rw [waveExp,coeff_rescale,coeff_exp,map_div₀,map_one,map_natCast,mul_one_div]

theorem waveStart (u : ℤ) : constantCoeff (waveExp S u) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,waveCoeff]
  simp

theorem waveAdd (u v : ℤ) : waveExp S u * waveExp S v = waveExp S (u+v) := by
  rw [waveExp,waveExp,waveExp,exp_mul_exp_eq_exp_add,Int.cast_add]

omit [CharZero S] in
theorem trace_power_series (ξ : S) (d j : ℕ) :
    coeff j (grouped (X+PowerSeries.C ξ) d) = jet ξ d j := by
  have e := grouped_map Polynomial.coeToPowerSeries.ringHom
    (Polynomial.X + Polynomial.C ξ) d
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_add,
    Polynomial.coe_X,Polynomial.coe_C] at e
  rw [← e,Polynomial.coeff_coe,jet]

def fourierMode (N : ℤ) (P : Sˣ) (ξ : S) (c : ℤ → ℤ → S) (y : ℤ × ℕ) :
    PowerSeries (PowerSeries S) :=
  PowerSeries.C (PowerSeries.C (P.val ^ (y.1+N) * c y.1 y.2) * waveExp S (y.1+N)) *
    grouped (X+PowerSeries.C (PowerSeries.C ξ)) y.2

theorem mode_row (y : ℤ × ℕ) (j : ℕ) :
    coeff j (fourierMode N P ξ c y) =
      PowerSeries.C (P.val ^ (y.1+N) * c y.1 y.2) * waveExp S (y.1+N) *
        PowerSeries.C (jet ξ y.2 j) := by
  have a := grouped_map (PowerSeries.map (PowerSeries.C (R:=S))) (X+PowerSeries.C ξ) y.2
  rw [map_add,map_X,map_C] at a
  rw [fourierMode,coeff_C_mul,← a,coeff_map,trace_power_series]

end
end EPI.Elliptic
