import Mathlib.Algebra.Polynomial.Taylor

/-! Endpoint parity by a first difference, without differentiating a two-variable polynomial. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset
open Polynomial
variable {K : Type*} [Field K] {p q : K[X]} {d : ℕ}

def Inner (d : ℕ) (p : K[X]) : Prop :=
  ∀ i : ℕ, 0 < i → i < d → p.eval (2*(i:K)-d) = 0

theorem top_taylor (h : p.natDegree ≤ d) (c : K) :
    (taylor c p).coeff d = p.coeff d := by
  rcases h.eq_or_lt with rfl|g
  · rw [coeff_taylor_natDegree,coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact g),
      coeff_eq_zero_of_natDegree_lt g]

theorem drop_top (v : 0 < d) (b : p.natDegree ≤ d) (c : p.coeff d = 0) :
    p.natDegree < d := by
  by_contra! t
  have u := le_antisymm b t
  rw [← u,coeff_natDegree,leadingCoeff_eq_zero] at c
  simp [c] at u
  omega

theorem shift_diff (v : 0 < d) (h : p.natDegree ≤ d) (x y : K) :
    (taylor x p - taylor y p).natDegree < d := by
  apply drop_top v
  · exact (natDegree_sub_le _ _).trans (max_le (by rwa [natDegree_taylor]) (by rwa [natDegree_taylor]))
  · rw [coeff_sub,top_taylor h,top_taylor h,sub_self]

theorem endpoint (h : p.natDegree < d) (g : Inner d p) :
    p.eval (-(d:K)) + (-1)^d * p.eval (d:K) = 0 := by
  induction d generalizing p with
  | zero => omega
  | succ d ih =>
    by_cases v : d = 0
    · subst d
      rw [eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)]
      simp
    have e (i : ℕ) (k : 0 < i) (j : i ≤ d) :
        p.eval (2*(i:K)-(d+1)) = 0 := by simpa using g i k (by omega)
    have t : Inner d (taylor (-1) p - taylor 1 p) := by
      intro i a b
      have m := e (i+1) (by omega) b
      rw [Nat.cast_add,Nat.cast_one] at m
      rw [eval_sub,taylor_eval,taylor_eval,show 2*(i:K)-d + -1 = 2*i-(d+1) by ring,
        show 2*(i:K)-d+1 = 2*(i+1)-(d+1) by ring,e i a b.le,m,sub_self]
    have k := ih (shift_diff (by omega) (Nat.lt_succ_iff.mp h) (-1) 1) t
    have r := e 1 (by decide) (by omega)
    rw [Nat.cast_one] at r
    rw [eval_sub,eval_sub,taylor_eval,taylor_eval,taylor_eval,taylor_eval,
      show -(d:K)+1=2*1-(d+1) by ring,show (d:K)+ -1=2*d-(d+1) by ring,r,e d (by omega) le_rfl,
      show -(d:K)+ -1 = -(d+1) by ring] at k
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    convert k using 1
    ring

end
end EPI.Elliptic
