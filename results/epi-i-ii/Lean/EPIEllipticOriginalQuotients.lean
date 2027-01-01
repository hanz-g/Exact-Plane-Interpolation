import EPIEllipticSlowInterval

/-! The deficit in (5.1) in the manuscript's quotient order, including the odd half-integer case. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Normal
open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)
open Module LinearMap PowerSeries EPI.Incidence.Coble.SmoothingWithArcs
open scoped LaurentSeries
variable {K : Type*} [Field K] {D : Coble.Div} {a : ℤ} {z : ℝ} {n : ℕ}

open Finset

def quotientLength (a : ℤ) (b : ℕ) (z : ℝ) (j : ℕ) := a - ⌊z*((b:ℝ)-j)⌋

theorem from_quotient (a : ℤ) (b n o : ℕ) (z : ℝ) (e : n+o = b) (j : ℕ) (h : j ≤ n) :
    rows a z o j = quotientLength a b z (n-j) := by
  rw [rows,quotientLength,← e,Nat.cast_add,Nat.cast_sub h]
  congr 2
  ring

theorem manuscript_loss (a x : ℤ) (b : ℕ) (z : ℝ) :
    2 * (-loss a x b z) =
      (b:ℤ)*((b:ℤ)-1-2*x) - 2 * ∑ j ∈ range b, quotientLength a b z j := by
  cases b with
  | zero =>
    rw [mul_neg,loss_twice]
    simp [EPI.Tail.floorSum]
  | succ n =>
    have u : amount n (rows a z 1) = ∑ j ∈ range (n+1), quotientLength a (n+1) z j := by
      rw [amount,← sum_range_reflect (quotientLength a (n+1) z)]
      refine sum_congr rfl fun j t => ?_
      exact from_quotient a _ n 1 z rfl j (by simp at t; omega)
    rw [← u,Nat.cast_succ]
    linarith only [(signs a x n z).1]

end
end EPI.Elliptic
