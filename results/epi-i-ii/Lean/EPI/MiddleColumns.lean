import EPI.TailDefinitions

/-! The column involution used to accelerate the floor sum in I §12.4. The shifted comparison avoids a reversed summation and unsigned subtractions. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

variable {a b i j n m p q r t : ℕ}

def floors (n q p r : ℕ) : ℕ := ∑ i ∈ range n, (p*i+r)/q

theorem count (u : 0 < b) (t : a/b ≤ n) :
    (∑ i ∈ range n, if n*b ≤ a+i*b then 1 else 0) = a/b := by
  let f (i : ℕ) := if n*b ≤ a+i*b then 1 else 0
  have z (i : ℕ) : n*b ≤ a+i*b ↔ n ≤ a/b+i := by
    rw [← Nat.le_div_iff_mul_le u, Nat.add_mul_div_right a i u]
  have l : ∑ i ∈ range (n-a/b), f i = 0 := by
    apply sum_eq_zero
    intro i h
    rw [mem_range] at h
    exact ite_eq_right (by rw [z]; omega)
  have w : ∑ i ∈ range (a/b), f (n-a/b+i) = a/b := by
    rw [sum_const_nat (m:=1),card_range,mul_one]
    intro i _
    exact ite_eq_left (by rw [z]; omega)
  have e := sum_range_add f (n-a/b) (a/b)
  rw [Nat.sub_add_cancel t,l,w,zero_add] at e
  exact e

theorem columns (u : 0 < q) (v : 0 < p) (s : r < q)
    (w : t < q) (e : p*n+r = q*m+t) :
    floors n q p r = floors m p q t := by
  unfold floors
  have f (i : ℕ) (h : i ∈ range n) : (p*i+r)/q ≤ m := by
      have a := Nat.mul_le_mul_left p (mem_range.mp h).le
      by_contra! c
      have d := (Nat.le_div_iff_mul_le u).mp (show m+1 ≤ (p*i+r)/q from c)
      nlinarith only [a,d,w,e]
  have g (j : ℕ) (h : j ∈ range m) : (q*j+t)/p ≤ n := by
    have a := Nat.mul_le_mul_left q (show j+1 ≤ m from mem_range.mp h)
    by_contra! c
    have d := (Nat.le_div_iff_mul_le v).mp (show n+1 ≤ (q*j+t)/p from c)
    nlinarith only [a,d,s,e,v]
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range m, if m*q ≤ p*i+r+j*q then 1 else 0 :=
      sum_congr rfl fun i h => (count u (f i h)).symm
    _ = ∑ j ∈ range m, ∑ i ∈ range n, if n*p ≤ q*j+t+i*p then 1 else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      have eq : m*q ≤ p*i+r+j*q ↔ n*p ≤ q*j+t+i*p :=
        ⟨fun a => by linarith only [e,a],fun a => by linarith only [e,a]⟩
      simp only [eq]
    _ = _ := sum_congr rfl fun j h => count v (g j h)

end
end EPI.Tail.Middle
