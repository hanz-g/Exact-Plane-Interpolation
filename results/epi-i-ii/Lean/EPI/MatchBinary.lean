import EPI.MatchTaylor

/-! Coordinate and dual bases for restriction and insertion at an odd
center. At parameter t the tangent point is (t,1) and its line is X-tY. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

open BiranII MvPolynomial EPI.Leading EPI.PolynomialJet EPIOneMarkedRees
variable {K : Type*} [Field K] {n : ℕ}

def chart (K : Type*) [Field K] (n : ℕ) : Basis (Fin (n+1)) K (forms K n) :=
  (Pi.basisFun K _).map (coordinates K n).symm

theorem chart_dual (i : Fin (n+1)) (p : forms K n) :
    (chart K n).dualBasis i p = coordinates K n p i := by
  rw [Basis.dualBasis_apply,chart,Basis.map_repr]
  exact Pi.basisFun_repr K _ _ i

theorem chart_value (K : Type*) [Field K] (i : Fin (n+1)) :
    (chart K n i).val = X 0 ^ i.val * X 1 ^ i.rev.val := by
  let p : R K := monomial (index i.val i.rev.val) 1
  have h : p ∈ forms K n :=
    isHomogeneous_monomial _ (by rw [index_degree,rev_total])
  have b : chart K n i = ⟨p,h⟩ := by
    apply (coordinates K n).injective
    rw [chart,Basis.map_apply,LinearEquiv.apply_symm_apply,Pi.basisFun_apply]
    funext j
    change (Pi.single i (1 : K) : Fin (n+1) → K) j = p.coeff (index j.val j.rev.val)
    unfold p
    simp only [coeff_monomial,index_eq,Pi.single_apply]
    by_cases e : i = j
    · subst i;simp
    have v : i.val ≠ j.val := fun g => e (Fin.ext g)
    simp [v,Ne.symm e]
  rw [b]
  change monomial (index i.val i.rev.val) (1:K) = _
  rw [index_monomial,map_one,one_mul]

variable [CharZero K]

def weight (K : Type*) [Field K] [CharZero K] (i : Fin (n+1)) : Kˣ :=
  Units.mk0 (((-1 : K)^i.val)*(n.choose i.val : K)) (mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'))

def powerBasis (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Basis (Fin (n+1)) K (forms K n) :=
  ((chart K n).reindex Fin.revPerm).unitsSMul (weight K)

theorem power_value (K : Type*) [Field K] [CharZero K] (i : Fin (n+1)) :
    (powerBasis K n i).val =
      ((-1 : K)^i.val * (n.choose i.val : K)) •
        ((X 0 : R K)^i.rev.val * X 1 ^ i.val) := by
  rw [powerBasis,Basis.unitsSMul_apply,Basis.reindex_apply]
  change ((-1 : K)^i.val * (n.choose i.val : K)) • (chart K n i.rev).val = _
  rw [chart_value,Fin.rev_rev]

theorem power_line (t : K) (n : ℕ) :
    (jet (powerBasis K n) t 0).val = ((X 0 : R K) - C t * X 1)^n := by
  rw [jet_zero,sub_eq_add_neg,add_comm (X 0 : R K),add_pow,← Fin.sum_univ_eq_sum_range]
  change (forms K n).subtype (∑ i, t^i.val • powerBasis K n i) = _
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,Submodule.subtype_apply,power_value,smul_eq_C_mul,smul_eq_C_mul,
    map_mul,map_pow,map_pow,map_neg,map_one,C_eq_natCast]
  rw [show i.rev.val = n-i.val by simp [Fin.rev]]
  rw [neg_eq_neg_one_mul (C t * X 1),mul_pow,mul_pow (C t) (X 1)]
  ring

end
end EPI.Matching
