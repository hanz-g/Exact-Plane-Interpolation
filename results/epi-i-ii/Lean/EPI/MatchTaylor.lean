import EPI.MatchInitial

/-! Normalization in the affine chart. The initial vectors are Hasse
derivatives, so the first term is evaluation and no division is necessary. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

open BiranII Polynomial
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {n : ℕ}

theorem chart_single (K : Type*) [Field K] (i : Fin n) :
    polynomialChart K n (Pi.single i 1) = X ^ i.val := by
  let x : degreeLT K n := ⟨X^i.val,mem_degreeLT.mpr (by rw [degree_X_pow];exact_mod_cast i.isLt)⟩
  have e : degreeLTEquiv K n x = Pi.single i 1 := by
    funext j
    change (X^i.val : K[X]).coeff j.val = _
    rw [coeff_X_pow,Pi.single_apply]
    simp [Fin.val_inj]
  rw [← e]
  change ((degreeLTEquiv K n).symm (degreeLTEquiv K n x)).val = _
  rw [LinearEquiv.symm_apply_apply]

theorem jet_formula (v : Fin n → V) (t : K) (j : Fin n) :
    jet v t j = ∑ i, (t^(i.val-j.val)*(i.val.choose j.val : K)) • v i := by
  unfold jet
  refine sum_congr rfl fun i _ => ?_
  rw [shift_coeff,chart_single,taylor_X_pow,coeff_X_add_C_pow]

theorem jet_zero (v : Fin (n+1) → V) (t : K) :
    jet v t 0 = ∑ i, t^i.val • v i := by simp [jet_formula]

theorem jet_map (f : V →ₗ[K] W) (v : Fin n → V) (t : K) (j : Fin n) :
    jet (fun i => f (v i)) t j = f (jet v t j) := by simp [jet,map_sum]

theorem jet_pair (f : Fin n → Dual K V) (t : K) (j : Fin n) (x : V) :
    jet f t j x = shift t n (fun i => f i x) j := by
  rw [jet,LinearMap.sum_apply,shift_entry]
  rfl

end
end EPI.Matching
