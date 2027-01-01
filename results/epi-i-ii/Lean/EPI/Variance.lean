import EPI.TotalTest

/-! A denominator-free variance criterion. Keep the exact equality
case (one section), and separate the maximal-rank input from the arithmetic. -/
namespace EPI.Ten
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

variable {K : Type*} [Field K] {p : Fin 10 → K × K}
variable {d m k : ℕ} {n : Fin 10 → ℕ}

def spread (n : Fin 10 → ℕ) :=
  10*(∑ i, n i ^ 2) - (∑ i, n i)^2

theorem length_twice (n : Fin 10 → ℕ) :
    2*jetLength n = ∑ i, n i ^ 2 + ∑ i, n i := by
  rw [jetLength,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tri_double]
  ring

theorem spread_lower (n : Fin 10 → ℕ) :
    (∑ i, n i)^2 + (∑ i, n i)%10*(10-(∑ i, n i)%10) ≤ 10*∑ i, n i^2 := by
  have := cost_twenty (∑ i, n i)
  have := (costs n).1
  have := length_twice n
  omega

theorem spread_sum (n : Fin 10 → ℕ) :
    ∑ i, (Int.ofNat (10*n i) - Int.ofNat (∑ j, n j))^2 = (10:ℤ)*spread n := by
  let s := ∑ i, n i
  have e : ∀ i, (Int.ofNat (10*n i) - Int.ofNat s)^2 =
      100*(↑(n i ^ 2) : ℤ) - 20*s*n i + (s:ℤ)^2 := by
    intro i
    simp only [Int.ofNat_eq_natCast,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    ring
  change ∑ i, (Int.ofNat (10*n i) - Int.ofNat s)^2 = _
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Nat.cast_sum,← Nat.cast_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,spread,Nat.cast_sub (by have := spread_lower n;omega)]
  unfold s
  push_cast
  ring

theorem length_twenty (n : Fin 10 → ℕ) :
    20*jetLength n = (∑ i, n i)^2+10*(∑ i, n i)+spread n := by
  unfold spread
  have := length_twice n
  have := spread_lower n
  omega

theorem variance_test (e : planeExact n p (d+1)) :
    (0 < planeDim n p (d+1) ↔ (∑ i, n i)^2+10*(∑ i, n i)+spread n ≤ 10*d*(d+3)) ∧
    (planeDim n p (d+1) = 1 ↔ (∑ i, n i)^2+10*(∑ i, n i)+spread n = 10*d*(d+3)) := by
  rw [← length_twenty]
  have t : 20*tri (d+1) = 10*d*(d+3)+20 := by
    nlinarith [tri_double (d+1)]
  unfold planeExact at e
  omega

end
end EPI.Ten
