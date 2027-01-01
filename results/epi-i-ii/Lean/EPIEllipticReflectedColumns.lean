import EPIEllipticAdjacentColumns

/-! The row equations of the full limiting matrix imply the endpoint system. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open Polynomial
variable {K : Type*} [Field K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ} {i : Fin (n+1)}

open scoped Classical
variable {p : Fin (n+1) → K[X]}

structure Kills (N : ℤ) (l : ℕ → ℤ) (Λ ξ : K) (p : Fin (n+1) → K[X]) : Prop where
  small : ∀ j, (p j).natDegree < len l j
  plain : ∀ i, ¬ Tied N l i → ∀ k : Fin (len l i),
    (column N l ξ p i).eval (2*(k.val:K)+1-len l i) = 0
  inner : ∀ i, Tied N l i → Inner (len l i) (column N l ξ p i)
  edge : ∀ i, Tied N l i →
    Λ*value N l ξ p i.rev + (column N l ξ p i).eval (-(len l i:K)) = 0

theorem Kills.system (a : Kills N l Λ ξ p) (b : Balanced n h l)
    (e : 2*N = n+h) : EndpointSystem Λ ξ (value N l ξ p) := by
  intro j
  by_cases t : Tied N l j
  · right
    have r := a.edge j t
    by_cases d : Second N l j
    · refine ⟨prev j,j.val,len l j,Nat.le_of_lt_succ j.isLt,?_⟩
      have u := a.inner (prev j) (d.same.mpr t)
      have w := a.inner j t
      have z := a.small (prev j)
      rw [d.len_eq b,column,ite_eq_right (d.first b)] at u
      rw [d.len_eq b] at z
      rw [column,ite_eq_left d] at w r
      have g := two_endpoints (j.val*ξ) (Nat.lt_succ_iff.mp z) (a.small j) u w
      have q : value N l ξ p (prev j) = (p (prev j)).eval ((len l j:K)+1) := by
        rw [value,ite_eq_left (d.same.mpr t),column,ite_eq_right (d.first b),d.len_eq b,Nat.cast_add,Nat.cast_one]
      rw [q,show value N l ξ p j = _ from ite_eq_left t,column,ite_eq_left d]
      exact (add_eq_zero_iff_eq_neg.mp r).trans (neg_eq_of_add_eq_zero_right g)
    · refine ⟨j,0,len l j,Nat.zero_le _,?_⟩
      have g := a.inner j t
      rw [column,ite_eq_right d] at g r
      have w := endpoint (a.small j) g
      rw [Nat.cast_zero,zero_mul,zero_mul,sub_zero,show value N l ξ p j = _ from ite_eq_left t,
        column,ite_eq_right d]
      exact (add_eq_zero_iff_eq_neg.mp r).trans (neg_eq_of_add_eq_zero_right w)
  · left
    exact ite_eq_right (mt (b.tied_rev e).mp t)

end
end EPI.Elliptic
