import EPIEllipticFloorRows

/-! Exact sizes for the two elliptic matrices. Index n denotes the lower degree b−1. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n i j : ℕ} {h x : ℤ} {m l : ℕ → ℤ}
variable {a : ℤ} {z : ℝ}
open EPI.Tail (floorSum)

def loss (a x : ℤ) (b : ℕ) (z : ℝ) :=
  (b:ℤ)*(2*a + 2*x - b + 1)/2 - floorSum b z

theorem loss_twice (a x : ℤ) (b : ℕ) (z : ℝ) :
    2*loss a x b z = b*(2*a+2*x-b+1) - 2*floorSum b z := by
  rw [loss, show (b:ℤ)*(2*a+2*x-b+1) = 2*(b*(a+x+1)) - b*(b+1) by ring]
  have := EPI.Tail.parity (b:ℤ)
  omega

theorem lower_size (a : ℤ) (n : ℕ) (z : ℝ) :
    amount n (rows a z 1) = (n+1:ℤ)*a - floorSum (n+1:ℕ) z := by
  rw [amount,rows_as_sum, sum_sub_distrib, floorSum,Int.toNat_natCast]
  simp
where
  rows_as_sum : rows a z 1 = fun i : ℕ => a - ⌊z+i*z⌋ := by
    funext i
    simp [rows,add_mul]

theorem higher_size (a : ℤ) (n : ℕ) (z : ℝ) :
    amount (n+1) (rows a z 0) = amount n (rows a z 1) + a := by
  rw [amount,sum_range_succ',amount,show rows a z 0 0 = a by simp [rows]]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp [rows,add_comm]

theorem signs (a x : ℤ) (n : ℕ) (z : ℝ) :
    2*amount n (rows a z 1) - (n+1:ℤ)*(n-2*x) = 2*loss a x (n+1) z ∧
    (n+2:ℤ)*(n+1-2*x) - 2*amount (n+1) (rows a z 0) =
      2*((n+1:ℤ)-a-x-loss a x (n+1) z) := by
  have g := loss_twice a x (n+1) z
  rw [higher_size,lower_size]
  push_cast at g ⊢
  constructor <;> linarith

end
end EPI.Elliptic
