import EPIEllipticTaylorCriterion

/-! A local section built from the unshifted characters. Recover it from the summable shifted moments. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {S : Type*} [Field S] [CharZero S] {n j k : ℕ} {N : ℤ} {r : ℕ → ℤ}
  {P : Sˣ} {ξ : S} {c : ℤ → ℤ → S}

variable {G : PowerSeries (PowerSeries S)}

theorem waveZero (S : Type*) [Field S] [CharZero S] : waveExp S 0 = 1 := by
  simp [waveExp]

theorem waveCancel (N : ℤ) (x : PowerSeries S) :
    waveExp S N * (waveExp S (-N) * x) = x := by
  rw [← mul_assoc,waveAdd,add_neg_cancel,waveZero,one_mul]

variable [TopologicalSpace S] [IsTopologicalRing S]

def localSum (N : ℤ) (P : Sˣ) (ξ : S) (c : ℤ → ℤ → S) :
    PowerSeries (PowerSeries S) :=
  PowerSeries.mk fun j => PowerSeries.mk fun k =>
    ∑' y, coeff k (coeff j (fourierMode N P ξ c y))

theorem mode_summable (u : ∀ k, Summable (rawRow N P ξ c j k)) (k : ℕ) :
    Summable (fun y => coeff k (coeff j (fourierMode N P ξ c y))) := by
  have r (t : ℕ) : Summable fun y =>
      coeff t (waveExp S (-N) * coeff j (fourierMode N P ξ c y)) := by
    exact ((u t).div_const (t.factorial:S)).congr fun y => (mode_coeff y j t).symm
  apply (summable_sum (s:=antidiagonal k) (fun p _ =>
    (r p.2).mul_left (coeff p.1 (waveExp S N)))).congr
  intro y
  rw [← coeff_mul,waveCancel]

theorem local_represents (u : ∀ j ≤ n, ∀ k, Summable (rawRow N P ξ c j k)) :
    Represents n N P ξ c (localSum N P ξ c) := by
  intro j b k
  rw [localSum,coeff_mk,coeff_mk]
  exact (mode_summable (u j b) k).hasSum

end
end EPI.Elliptic
