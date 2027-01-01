import EPIEllipticReflectedColumns
import Mathlib.Algebra.Polynomial.Roots

/-! Vandermonde elimination with the endpoint estimate. A characteristic-zero limiting row relation is zero. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open Polynomial
variable {K : Type*} [Field K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ} {i : Fin (n+1)}

open scoped Classical
variable {p : Fin (n+1) → K[X]}
variable [CharZero K]

theorem on_grid {d : ℕ} (g : K[X]) (a : g.natDegree < d)
    (c : K) (u : ∀ k : Fin d, g.eval (2*(k.val:K)+c-d) = 0) : g = 0 := by
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero g ?_ u (by rwa [Fintype.card_fin])
  intro i j e
  simp only [sub_left_inj,add_left_inj] at e
  have h : (i.val:K) = j.val := mul_left_cancel₀ (by norm_num : (2:K) ≠ 0) e
  exact Fin.ext (by exact_mod_cast h)

theorem Kills.block (a : Kills N l Λ ξ p) (u : value N l ξ p = 0)
    (e : column N l ξ p i = p i) : p i = 0 := by
  by_cases t : Tied N l i
  · have b := congrFun u i
    rw [value,ite_eq_left t,e,Pi.zero_apply] at b
    have q := a.inner i t
    rw [e] at q
    refine on_grid _ (a.small i) 2 fun k => ?_
    rcases Nat.lt_or_eq_of_le (show k.val+1 ≤ len l i by omega) with r|r
    · have m := q (k.val+1) (by omega) r
      push_cast at m
      rw [show 2*(k.val:K)+2 = 2*(k.val+1) by ring,m]
    · have z : (k.val:K)+1 = len l i := by exact_mod_cast r
      rw [show 2*(k.val:K)+2-len l i = (len l i:K) by rw [← z]; ring,b]
  · have q := a.plain i t
    rw [e] at q
    exact on_grid _ (a.small i) 1 q

theorem Kills.zero (a : Kills N l Λ ξ p) (b : Balanced n h l)
    (v : value N l ξ p = 0) : p = 0 := by
  funext i
  apply a.block v
  by_cases d : Second N l i
  · have r := a.block (i:=prev i) v (ite_eq_right (d.first b))
    rw [column,ite_eq_left d,joined,r,mul_zero,add_zero]
  · exact ite_eq_right d

theorem no_relation (a : Kills N l Λ ξ p) (b : Balanced n h l) (e : 2*N = n+h)
    (v : AbsoluteValue K ℝ) (t : 1 + n * v ξ < v Λ) : p = 0 :=
  a.zero b (endpoint_bound v t (a.system b e))

end
end EPI.Elliptic
