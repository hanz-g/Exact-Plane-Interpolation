import EPI.MatchPowerJet

/-! Reconstruct a binary form from its Hasse jets in the moving chart.
The same direction p appears in the input and in the output power. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

open BiranII MvPolynomial EPI.Leading EPI.PolynomialJet EPIOneMarkedRees
variable {K : Type*} [Field K] {n : ℕ}

theorem form_eval (f : forms K n) (x : K) :
    eval (markCoordinate (x,1)) f.val =
      (polynomialChart K (n+1) (coordinates K n f)).eval x := by
  have e : ∑ i, coordinates K n f i • (chart K n i).val = f.val := by
    have h : (chart K n).repr f = (coordinates K n f : Fin (n+1) → K) := by
      funext i
      simpa only [Basis.dualBasis_apply] using (chart_dual i f)
    have y := congrArg (forms K n).subtype ((chart K n).sum_repr f)
    rw [map_sum] at y
    rw [← h]
    simpa only [map_smul,Submodule.subtype_apply] using y
  rw [← e,map_sum,← univ_chart,homValue]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_C_mul,chart_value,map_mul,map_mul,map_pow,map_pow,eval_C,eval_X,eval_X]
  change _ * (x ^ _ * (1:K)^_) = _
  ring

theorem form_ext [Infinite K] {f g : forms K n}
    (h : ∀ x : K, eval (markCoordinate (x,1)) f.val = eval (markCoordinate (x,1)) g.val) :
    f = g := by
  apply (coordinates K n).injective
  apply polynomialChart_injective
  apply Polynomial.funext
  intro x
  rw [← form_eval,← form_eval,h]

theorem shifted_form [Infinite K] (p : K) (f : forms K n) :
    ∑ i, shift p (n+1) (coordinates K n f) i • monomialAt p i = f.val := by
  let v := shift p (n+1) (coordinates K n f)
  let g : forms K n := ⟨∑ i, v i • monomialAt p i, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (monomial_hom p i)⟩
  change g.val = f.val
  apply congrArg Subtype.val
  apply form_ext
  intro x
  have h := univ_chart v (x-p)
  unfold v at h
  rw [shift_chart,Polynomial.taylor_eval,sub_add_cancel,← form_eval] at h
  rw [← h]
  change eval _ (∑ i, v i • monomialAt p i) = _
  rw [map_sum,homValue]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_C_mul,monomialAt,axis,map_mul,map_mul,map_pow,map_pow,map_sub,
    map_mul,eval_C,eval_C,eval_X,eval_X]
  change v i * ((x-p*1)^i.val*(1:K)^i.rev.val) = v i * (x-p)^i.val * 1^i.rev.val
  ring

end
end EPI.Matching
