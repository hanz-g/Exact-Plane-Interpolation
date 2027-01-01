import EPI.MatchBinary

/-! Taylor coefficients of a polynomial curve are characterized by
translation of its values. The coefficient space can be arbitrary. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

open BiranII
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

theorem jet_eval (v : Fin (n+1) → V) (t : K) (c : Dual K V) :
    c (jet v t 0) = (polynomialChart K (n+1) (fun i => c (v i))).eval t := by
  rw [jet_zero,map_sum,← univ_chart]
  simp only [homValue,one_pow,one_mul,map_smul,smul_eq_mul,mul_comm]

theorem jet_at (v : Fin (n+1) → V) (t : K) (c : Dual K V) (j : Fin (n+1)) :
    c (jet v t j) = shift t (n+1) (fun i => c (v i)) j := by
  rw [jet,map_sum,shift_entry]
  simp only [map_smul,smul_eq_mul]

theorem transport [Infinite K] {v w : Fin (n+1) → V} {p : K}
    (h : ∀ t, jet v (t+p) 0 = jet w t 0) (j : Fin (n+1)) :
    jet v p j = w j := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro c
  have e : shift p (n+1) (fun i => c (v i)) = fun i => c (w i) := by
    apply polynomialChart_injective
    rw [shift_chart]
    apply Polynomial.funext
    intro t
    rw [Polynomial.taylor_eval,← jet_eval,← jet_eval,h]
  rw [map_sub,jet_at,e,sub_self]

end
end EPI.Matching
