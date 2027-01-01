import EPI.TailDrift

/-! The arbitrary length floor-sum discrepancy estimate of Part I §12.3, including an incomplete last block. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {p q n : ℕ}

theorem drift_add (x z : ℝ) (q n : ℕ) :
    drift x z (q+n) = drift x z q + drift (x+q*z) z n := by
  have g (i : ℕ) : x + ((q+i:ℕ):ℝ)*z = (x+q*z)+i*z := by push_cast;ring
  simp only [drift,sum_range_add,g]
  push_cast
  ring

theorem short_block (x z : ℝ) (n : ℕ) : |drift x z n| ≤ (n:ℝ)/2 := by
  unfold drift
  have t : 0 ≤ ∑ i ∈ range n, Int.fract (x+i*z) :=
    sum_nonneg fun _ _ => Int.fract_nonneg _
  have d : (∑ i ∈ range n, Int.fract (x+i*z)) ≤ ∑ _ ∈ range n, (1:ℝ) :=
    sum_le_sum fun _ _ => (Int.fract_lt_one _).le
  simp at d
  rw [abs_le]
  constructor <;> linarith

def per_term (p q : ℕ) (z : ℝ) : ℝ :=
  1/(2*q) + (q-1)*|z-(p:ℝ)/q|/2

theorem partial_bound (b : Nat.Coprime p q) (h : 0 < q) (x z : ℝ) (n : ℕ) :
    |drift x z n| ≤ n * per_term p q z + (q-1)/2 := by
  have a : (1:ℝ) ≤ q := by exact_mod_cast h
  have g : 0 ≤ per_term p q z := by
    have t : 0 ≤ (q:ℝ)-1 := by linarith
    unfold per_term
    positivity
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases e : n < q
    · have y : (n:ℝ) + 1 ≤ q := by exact_mod_cast (show n+1 ≤ q from e)
      refine (short_block x z n).trans ?_
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) g]
    let m := n-q
    have d : n = q+m := by omega
    have u := ih m (by omega) (x+q*z)
    have k : |drift x z q| ≤ q * per_term p q z := by
      apply (block_step b h x z).trans_eq
      have s : (0:ℝ)<q := by linarith
      unfold per_term
      field_simp
    rw [d,drift_add,Nat.cast_add]
    exact (abs_add_le ..).trans (by linarith)

def discrepancy (n : ℕ) (z : ℝ) := drift z z n / n

theorem discrepancy_bound (b : Nat.Coprime p q) (h : 0 < q) (a : 0 < n) (z : ℝ) :
    |discrepancy n z| ≤ 1/(2*q) + (q-1)/2 * (|z-(p:ℝ)/q| + 1/n) := by
  have t : (0:ℝ)<n := by exact_mod_cast a
  rw [discrepancy,abs_div,abs_of_pos t,div_le_iff₀ t]
  apply (partial_bound b h z z n).trans_eq
  unfold per_term
  field_simp
  ring

end
end EPI.Tail
