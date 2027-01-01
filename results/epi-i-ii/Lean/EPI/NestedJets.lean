import EPI.FiveCertificate

/-! Increasing the remainder by one amounts to multiplication by z.
The jet expansion is triangular in the graph coordinate z−X². -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open Polynomial
variable {n U L : ℕ}

abbrev Tag := ℕ × ℕ

def shiftTag (δ : ℕ) (a : Tag) : Tag := (a.1, a.2+δ)

def term (r : ℕ) (a : Tag) (v : F) : F[X] :=
  monomial (a.1+2*(a.2-r)) ((a.2.choose r : F) * v)

def linePoly (r : ℕ) (a : Fin n → Tag) (v : Fin n → F) :=
  ∑ i, term r (a i) (v i)

theorem shift_zero (a : Tag) (v : F) : term 0 (shiftTag 1 a) v = X^2 * term 0 a v := by
  rcases a with ⟨i,j⟩
  simp only [term,shiftTag,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,
    ← C_mul_X_pow_eq_monomial]
  rw [show i+2*(j+1) = i+2*j+2 by omega,pow_add]
  ring

theorem shift_succ (r : ℕ) (a : Tag) (v : F) :
    term (r+1) (shiftTag 1 a) v = X^2 * term (r+1) a v + term r a v := by
  rcases a with ⟨i,j⟩
  simp only [term,shiftTag,Nat.choose_succ_succ,Nat.succ_sub_succ_eq_sub,
    Nat.cast_add,add_mul,map_add]
  rw [add_comm]
  congr 1
  by_cases h : j < r+1
  · simp [Nat.choose_eq_zero_of_lt h]
  rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,
    show i+2*(j-r) = i+2*(j-(r+1))+2 by omega,pow_add]
  ring

theorem line_zero (a : Fin n → Tag) (v : Fin n → F) :
    linePoly 0 (shiftTag 1 ∘ a) v = X^2 * linePoly 0 a v := by
  simp only [linePoly,Function.comp_apply,shift_zero,Finset.mul_sum]

theorem line_succ (r : ℕ) (a : Fin n → Tag) (v : Fin n → F) :
    linePoly (r+1) (shiftTag 1 ∘ a) v = X^2 * linePoly (r+1) a v + linePoly r a v := by
  simp only [linePoly,Function.comp_apply,shift_succ,Finset.sum_add_distrib,Finset.mul_sum]

theorem jet_eval (b : F) (r l : ℕ) (a : Fin n → Tag) (v : Fin n → F) :
    (taylor (-b) (linePoly r a v)).coeff l =
      ∑ i, jet b (a i).1 (a i).2 r l * v i := by
  rw [taylor_coeff,linePoly,map_sum,eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term,hasseDeriv_monomial,eval_monomial,jet]
  ring

def jetGood (U : ℕ) (a : Fin n → Tag) (v : Fin n → F) :=
  ∀ i s r l, l < U - 2*r → ∑ j, jet (anchor i s) (a j).1 (a j).2 r l * v j = 0

theorem jetGood_iff (a : Fin n → Tag) (v : Fin n → F) :
    jetGood U a v ↔ ∀ i s r, (X-C (-(anchor i s : F)))^(U-2*r) ∣ linePoly r a v := by
  simp only [jetGood,X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff,jet_eval]

theorem jetGood.shift {a : Fin n → Tag} {v : Fin n → F} (h : jetGood U a v) :
    jetGood U (shiftTag 1 ∘ a) v := by
  rw [jetGood_iff] at h ⊢
  intro i s r
  cases r with
  | zero =>
    rw [line_zero]
    exact dvd_mul_of_dvd_right (h i s 0) _
  | succ r =>
    rw [line_succ]
    exact dvd_add (dvd_mul_of_dvd_right (h i s (r+1)) _)
      (dvd_trans (pow_dvd_pow _ (by omega : U-2*(r+1) ≤ U-2*r)) (h i s r))

end
end EPI.Roster.Five
