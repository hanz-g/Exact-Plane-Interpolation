import EPI.MatchTransport

/-! Every Hasse derivative of the moving power, with its exact
nonzero signed binomial coefficient. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

open BiranII MvPolynomial EPI.Leading EPI.PolynomialJet EPIOneMarkedRees
variable {K : Type*} [Field K] {n : ℕ}

def axis (t : K) : R K := X 0 - C t * X 1

def monomialAt (p : K) (i : Fin (n+1)) : R K := axis p ^ i.val * X 1 ^ i.rev.val

theorem axis_hom (p : K) : IsHomogeneous (axis p) 1 := by
  refine (isHomogeneous_X _ _).sub ?_
  rw [← smul_eq_C_mul]
  exact (forms K 1).smul_mem p (isHomogeneous_X _ _)

theorem monomial_hom (p : K) (i : Fin (n+1)) : monomialAt p i ∈ forms K n := by
  have x := ((axis_hom p).pow i.val).mul ((isHomogeneous_X K (1:Fin 2)).pow i.rev.val)
  rw [one_mul,one_mul,rev_total] at x
  exact x

variable [CharZero K]

theorem power_jet (p : K) (j : Fin (n+1)) :
    (jet (powerBasis K n) p j).val = (weight K j : K) • monomialAt p j.rev := by
  let v := fun i => (forms K n).subtype (powerBasis K n i)
  let w := fun i : Fin (n+1) => (weight K i : K) • monomialAt p i.rev
  have h (t : K) : jet v (t+p) 0 = jet w t 0 := by
    unfold v
    rw [jet_map,Submodule.subtype_apply,power_line]
    rw [show (X 0 : R K) - C (t+p)*X 1 = axis p - C t*X 1 by
      rw [axis,map_add];ring]
    rw [jet_zero,sub_eq_add_neg,add_comm (axis p),add_pow,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    change _ = t^i.val • (((-1:K)^i.val * (n.choose i.val : K)) • monomialAt p i.rev)
    rw [monomialAt,Fin.rev_rev,smul_eq_C_mul,smul_eq_C_mul,
      map_mul,map_pow,map_pow,map_neg,map_one,C_eq_natCast]
    rw [show i.rev.val = n-i.val by simp [Fin.rev]]
    rw [neg_eq_neg_one_mul (C t * X 1),mul_pow,mul_pow (C t) (X 1)]
    ring
  have g := transport h j
  unfold v at g
  rw [jet_map] at g
  exact g

end
end EPI.Matching
