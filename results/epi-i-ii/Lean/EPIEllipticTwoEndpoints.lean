import EPIEllipticEndpointParity

/-! A shift by one extracts the endpoint correction on every two-row run. No factorial division. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset
open Polynomial
variable {K : Type*} [Field K] {p q : K[X]} {d : ℕ}

def joined (b : K) (p q : K[X]) := q + C b * p

theorem joined_eval (b : K) (p q : K[X]) (x : K) :
    (joined b p q).eval x = q.eval x + b*p.eval x := by
  simp [joined]

theorem two_endpoints (b : K) (u : p.natDegree ≤ d) (v : q.natDegree < d)
    (t : Inner (d+1) p) (w : Inner d (joined b p q)) :
    (joined b p q).eval (-(d:K)) + (-1)^d *
      ((joined b p q).eval (d:K) - b*p.eval ((d:K)+1)) = 0 := by
  let f := joined b p q - C b * taylor 1 p
  have a : f.natDegree < d := by
    have s : (p - taylor 1 p).natDegree < d := by
      apply drop_top (by omega)
      · exact (natDegree_sub_le _ _).trans (max_le u (by rwa [natDegree_taylor]))
      · rw [coeff_sub,top_taylor u,sub_self]
    have h : f = q + C b * (p-taylor 1 p) := by unfold f joined; ring
    rw [h]
    exact lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt v ((natDegree_C_mul_le _ _).trans_lt s))
  have r (i : ℕ) (m : i < d) :
      p.eval (2*(i:K)-d+1) = 0 := by
    have e := t (i+1) (by omega) (by omega)
    push_cast at e
    rw [show 2*(i:K)-d+1 = 2*(i+1)-(d+1) by ring,e]
  have j : Inner d f := by
    intro i e h
    unfold f
    rw [eval_sub,eval_mul,eval_C,taylor_eval,w i e h,r i h,mul_zero,sub_zero]
  have k := endpoint a j
  have h : p.eval (-(d:K)+1) = 0 := by simpa using r 0 (by omega)
  simpa only [f,eval_sub,eval_mul,eval_C,taylor_eval,h,mul_zero,sub_zero] using k

end
end EPI.Elliptic
