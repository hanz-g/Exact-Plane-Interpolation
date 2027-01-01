import EPI.MiddleColumns

/-! A structurally recursive, kernel-reducible floor sum. The denominator itself suffices as recursion fuel. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

variable {a b i j n m p q r t : ℕ}

def base (n q p r : ℕ) := p/q*(n*(n-1)/2)+r/q*n

def run : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, n, q, p, r =>
    let x := p%q
    let y := x*n + r%q
    base n q p r + if x == 0 || y < q then 0 else run k (y/q) x q (y%q)

def evaluate (n q p r : ℕ) := run q n q p r

theorem divide (u : 0 < q) (p r i : ℕ) :
    (p*i+r)/q = (p/q*i+r/q)+(p%q*i+r%q)/q := by
  have e : p*i+r = (p%q*i+r%q)+(p/q*i+r/q)*q := by
    linarith only [congrArg (fun z => z*i) (Nat.mod_add_div p q),Nat.mod_add_div r q]
  rw [e,Nat.add_mul_div_right _ _ u,add_comm]

theorem step (u : 0 < q) (n p r : ℕ) :
    floors n q p r = base n q p r + floors n q (p%q) (r%q) := by
  unfold floors base
  calc
    _ = ∑ i ∈ range n, ((p/q*i+r/q)+(p%q*i+r%q)/q) :=
      sum_congr rfl fun i _ => divide u p r i
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_range_id,sum_const,card_range,
        smul_eq_mul,mul_comm n (r/q)]

theorem vanishes (e : p = 0 ∨ p*n+r < q) (s : r < q) : floors n q p r = 0 := by
  apply sum_eq_zero
  intro i h
  apply Nat.div_eq_of_lt
  rcases e with e|e
  · simpa [e] using s
  · have := Nat.mul_le_mul_left p (mem_range.mp h).le
    omega

theorem correct (u : 0 < q) (w : q ≤ a) : run a n q p r = floors n q p r := by
  induction a generalizing n q p r with
  | zero => omega
  | succ a ih =>
    rw [run,step u]
    apply congrArg (base n q p r + ·)
    have x := Nat.mod_lt p u
    have y := Nat.mod_lt r u
    split
    next h =>
      simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      exact (vanishes h y).symm
    next h =>
      simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      have v : 0 < p%q := by omega
      rw [ih v (by omega)]
      exact (columns u v y (Nat.mod_lt _ u) (Nat.div_add_mod _ _).symm).symm

theorem evaluate_eq (u : 0 < q) (n p r : ℕ) : evaluate n q p r = floors n q p r :=
  correct u le_rfl

end
end EPI.Tail.Middle
