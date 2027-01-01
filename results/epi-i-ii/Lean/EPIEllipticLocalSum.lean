import EPIEllipticFormalCharacter

/-! Coefficientwise convergence of Fourier modes through all the required transverse degrees. Changing the frame by exp(−NX). -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {S : Type*} [Field S] [CharZero S] {n j k : ℕ} {N : ℤ} {r : ℕ → ℤ}
  {P : Sˣ} {ξ : S} {c : ℤ → ℤ → S}

variable {G : PowerSeries (PowerSeries S)}

theorem mode_coeff (y : ℤ × ℕ) (j k : ℕ) :
    coeff k (waveExp S (-N) * coeff j (fourierMode N P ξ c y)) =
      rawRow N P ξ c j k y / k.factorial := by
  rw [mode_row,← mul_assoc,mul_left_comm (waveExp S (-N)),waveAdd,
    show -N+(y.1+N) = y.1 by ring,coeff_mul_C,coeff_C_mul,waveCoeff,rawRow]
  ring

variable [TopologicalSpace S] [IsTopologicalRing S]

def Represents (n : ℕ) (N : ℤ) (P : Sˣ) (ξ : S) (c : ℤ → ℤ → S)
    (G : PowerSeries (PowerSeries S)) : Prop :=
  ∀ j ≤ n, ∀ k, HasSum (fun y => coeff k (coeff j (fourierMode N P ξ c y)))
    (coeff k (coeff j G))

theorem Represents.weighted (h : Represents n N P ξ c G) (b : j ≤ n) (k : ℕ)
    (a : PowerSeries S) :
    HasSum (fun y => coeff k (a * coeff j (fourierMode N P ξ c y)))
      (coeff k (a * coeff j G)) := by
  rw [coeff_mul]
  have z := hasSum_sum (s:=antidiagonal k) (fun p _ => (h j b p.2).mul_left (coeff p.1 a))
  exact z.congr_fun fun y => coeff_mul k a _

theorem Represents.raw (h : Represents n N P ξ c G) (b : j ≤ n) (k : ℕ) :
    HasSum (rawRow N P ξ c j k)
      (coeff k (waveExp S (-N) * coeff j G) * k.factorial) := by
  refine ((h.weighted b k (waveExp S (-N))).mul_right (k.factorial:S)).congr_fun ?_
  intro y
  rw [mode_coeff,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

end
end EPI.Elliptic
