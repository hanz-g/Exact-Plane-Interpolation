import EPI.UpperCut

/-! Removing the graph shifts the paired matching rows by exactly one.
The new factors may differ at the two branches. Only their nonvanishing
will be needed after this step. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

variable {K : Type*} [Field K] {H P U L : ℕ}
variable {A B D : Contact → K}

def next (A B D : Contact → K) (e : Contact) := B e * (4*A e^2*D e)

theorem off_linear [Infinite K] (c : K) (f g : K[X])
    (h : ∀ t, 1+c*t ≠ 0 → f.eval t = g.eval t) : f = g := by
  have z : (1 : K[X]) + C c * X ≠ 0 := by
    intro e
    have b := congrArg (eval 0) e
    simp at b
  refine eq_of_infinite_eval_eq _ _ ((finite_setOfPred_isRoot z).infinite_compl.mono ?_)
  intro t ht
  apply h
  change ¬ IsRoot _ t at ht
  simpa [IsRoot.def] using ht

theorem shift_J [Infinite K] (A B D : Contact → K)
    (v : Col (H+2) (P+1) → K) (w : Col H P → K)
    (he : encode v = Direct.L K * encode w) (e : Contact) :
    J A B D v e = X * J A (next A B D) D w e := by
  refine off_linear (D e) _ _ fun t ht => ?_
  rw [eval_mul,eval_X,J_eval _ _ _ _ _ _ ht,J_eval _ _ _ _ _ _ ht,he,
    eval₂_mul,Direct.L,eval₂_sub,eval₂_X,eval₂_C,coe_evalRingHom,eval_pow,eval_X,next,pow_add]
  field_simp
  ring

theorem shift_matched [Infinite K] (v : Col (H+2) (P+1) → K) (w : Col H P → K)
    (he : encode v = Direct.L K * encode w) (hm : Matched A B D v (L+1)) :
    Matched A (next A B D) D w L := by
  intro g i k h
  have b := hm g i (k+1) (Nat.succ_le_succ h)
  rwa [shift_J A B D v w he,shift_J A B D v w he,coeff_X_mul,coeff_X_mul] at b

theorem next_ne [CharZero K] (reg : Regular A) (hb : ∀ e, B e ≠ 0) (hd : ∀ e, D e ≠ 0)
    (e : Contact) : next A B D e ≠ 0 :=
  mul_ne_zero (hb _) (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (reg.nonzero e))) (hd _))

end
end EPI.Roster.Upper
