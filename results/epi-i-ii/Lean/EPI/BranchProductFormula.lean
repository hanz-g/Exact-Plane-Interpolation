import EPI.BranchQuartic

/-! The product formula in any translated parameter. No root counting
with multiplicity is left implicit. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]

def T (c : K) := X - C c

theorem T_at (c a : K) : (T c).eval (a+c) = a := by
  rw [T,eval_sub,eval_X,eval_C,add_sub_cancel_right]

theorem T_degree (c : K) : (T c).natDegree = 1 := natDegree_X_sub_C _

theorem all_dvd {a : Contact → K} (sep : Function.Injective a)
    {m : ℕ} {p : K[X]} (h : ∀ e, (X-C (a e))^m ∣ p) : product a ^ m ∣ p := by
  rw [product,← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime ?_ (fun e _ => h e)
  intro i _ j _ ne
  exact (isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (sep.ne ne)))).pow

theorem H_degree [CharZero K] (c : K) :
    (H ((T c)^5)).natDegree = 20 ∧ (H ((T c)^5)).leadingCoeff = 704969 := by
  let a := C (704969 : K)*(T c)^20
  let b := C (60611492 : K)*(T c)^15 + C (62005410 : K)*(T c)^10 +
    C (60658484 : K)*(T c)^5 - 1
  have h : H ((T c)^5) = a - b := by
    simp only [a,b,H,branchForm,map_ofNat]
    ring
  have d : a.natDegree = 20 := by
    unfold a
    rw [natDegree_C_mul (by norm_num : (704969 : K) ≠ 0),
      natDegree_pow,T_degree]
  have e : b.natDegree < a.natDegree := by
    rw [d]
    apply lt_of_le_of_lt (natDegree_sub_le ..)
    rw [natDegree_one,max_lt_iff]
    refine ⟨lt_of_le_of_lt (natDegree_add_le ..) ?_, by decide⟩
    rw [max_lt_iff]
    refine ⟨lt_of_le_of_lt (natDegree_add_le ..) ?_,lt_of_le_of_lt (natDegree_C_mul_le ..) ?_⟩
    · rw [max_lt_iff]
      refine ⟨lt_of_le_of_lt (natDegree_C_mul_le ..) ?_,lt_of_le_of_lt (natDegree_C_mul_le ..) ?_⟩ <;>
        rw [natDegree_pow,T_degree] <;> decide
    rw [natDegree_pow,T_degree]
    decide
  rw [h,natDegree_sub_eq_left_of_natDegree_lt e,leadingCoeff_sub_of_degree_lt (degree_lt_degree e)]
  refine ⟨d,?_⟩
  unfold a T
  rw [leadingCoeff_mul,leadingCoeff_C,
    ((monic_X_sub_C c).pow 20).leadingCoeff,mul_one]

variable [CharZero K] [IsAlgClosed K]

def param (c : K) := fun e => coords K e + c

theorem param_inj (c : K) : Function.Injective (param c) :=
  fun _ _ e => (coords_regular K).injective (add_right_cancel e)

theorem param_eval (c : K) (e : Contact) : (T c).eval (param c e) = coords K e :=
  T_at _ _

theorem formula (c : K) :
    H ((T c)^5) = 704969 * product (param c) := by
  have d : product (param c) ∣ H ((T c)^5) := by
    rw [← pow_one (product _)]
    apply all_dvd (param_inj c)
    intro e
    rw [pow_one,dvd_iff_isRoot,IsRoot.def]
    simp only [H,branchForm,eval_add,eval_mul,eval_pow,eval_sub,eval_ofNat,eval_one,param_eval]
    exact all_roots K e
  have deg : (H ((T c)^5)).natDegree ≤ (product (param c)).natDegree :=
    (H_degree c).1.le.trans_eq (product_degree _).symm
  rw [eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (monic_prod_X_sub_C (param c) _) d deg,(H_degree c).2,map_ofNat]
  rfl

theorem formula_deriv (c : K) :
    H' ((T c)^5) * (5 * T c ^ 4) = 704969 * derivative (product (param c)) := by
  have e := congrArg derivative (formula c)
  simp only [H,branchForm,derivative_add,derivative_sub,derivative_mul,derivative_one,
    derivative_ofNat,derivative_pow,show derivative (T c) = 1 from derivative_X_sub_C c,Nat.cast_ofNat,map_ofNat,
    Nat.reduceSub] at e
  unfold H' diffForm
  linear_combination e

theorem formula_tangent (c : K) (e : Contact) :
    5 * coords K e ^ 4 * H' (coords K e ^ 5) = 704969 * tangent (param c) e := by
  have h := congrArg (eval (param c e)) (formula_deriv c)
  simp only [H',diffForm,eval_sub,eval_mul,eval_pow,eval_ofNat,eval_one,param_eval] at h
  rw [tangent,mul_comm]
  exact h

theorem tangent_signed (c : K) (g : Fin 5) (i : Fin 2) :
    tangent (param c) (g,i,false) * (coords K (g,i,true))^6 +
    tangent (param c) (g,i,true) * (coords K (g,i,false))^6 = 0 := by
  apply mul_left_cancel₀ (by norm_num : (704969 : K) ≠ 0)
  rw [mul_zero,mul_add,← mul_assoc,← mul_assoc 704969,← formula_tangent,← formula_tangent]
  have s := signed_roots K g i
  dsimp only at s
  linear_combination 5*s

end
end EPI.Roster.Direct
