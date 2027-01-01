import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single rational comparison beyond one million. Two applications of Bernoulli's inequality replace the logarithmic estimates. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
variable {j n k A : ℕ} {x : ℝ}

/-- The comparison point works for both pairs of cutoffs in the paper. -/
def radius : ℝ := 1+1/20000

theorem radius_ge : 1 ≤ radius := by unfold radius; norm_num
theorem radius_pos : 0 < radius := zero_lt_one.trans_le radius_ge

theorem jump : (1.5:ℝ) ≤ radius^10000 := by
  have g := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/20000 by norm_num) 10000
  rw [show (1.5:ℝ) = 1 + (↑(10000:ℕ):ℝ)*(1/20000) by norm_num]
  exact g

theorem initial {m : ℕ} (a : 500000 ≤ m-2) (b : (m:ℝ) ≤ 1000001) :
    11*(m:ℝ) < radius^(m-2) := by
  calc
    _ ≤ 11*1000001 := by linarith only [b]
    _ < (1.5:ℝ)^50 := by norm_num
    _ ≤ (radius^10000)^50 := pow_le_pow_left₀ (by norm_num) jump _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ radius_ge a

theorem from_base {N : ℕ} (a : 500002 ≤ N) (b : N ≤ 1000001) (p : N ≤ j) : 11*(j:ℝ) < radius^(j-2) := by
  induction j, p using Nat.le_induction with
  | base => exact initial (m:=N) (by omega) (by exact_mod_cast b)
  | succ j p h =>
    have a : (500002:ℝ) ≤ j := by exact_mod_cast (a.trans p)
    rw [Nat.cast_add,Nat.cast_one,show j+1-2 = j-2+1 by omega,pow_succ]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right h radius_pos)
    unfold radius
    linarith only [a]

theorem growth (p : 1000001 ≤ j) : 11*(j:ℝ) < radius^(j-2) :=
  from_base (by decide) le_rfl p

theorem close (p : 1000001 ≤ j) (g : x^(j-2) ≤ 11*j) : x < radius := by
  by_contra! h
  have a := pow_le_pow_left₀ radius_pos.le h (j-2)
  exact (growth p).not_ge (a.trans g)

theorem limit (p : k ≤ 4000) : radius^k ≤ 1.25 := by
  have h : 0.8 ≤ (1+(-1/20000:ℝ))^k := by
    refine le_trans ?_ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ -1/20000) k)
    have v : (k:ℝ) ≤ 4000 := by exact_mod_cast p
    linarith only [v]
  have m : radius^k * (1+(-1/20000:ℝ))^k ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ <;> unfold radius <;> norm_num
  linarith only [m,mul_le_mul_of_nonneg_left h (pow_nonneg radius_pos.le k)]

end
end EPI.Period
