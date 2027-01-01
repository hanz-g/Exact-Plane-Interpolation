import EPIPaperISexticOriginalCobleActualEulerCoframeFieldScale
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! The actual twenty original branch labels in (13.5), not the separate
modular sample. In the polynomial variable z this proves the even/odd
rows of the manuscript transformation and its literal determinant. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u

private theorem expand_contract_parity {K : Type u} [Field K] (p : Polynomial K) :
    expand K 2 (contract 2 p) + X * expand K 2 (contract 2 p.divX) = p := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  cases n with
  | zero =>
    simp [coeff_expand (by decide : 0 < (2 : ℕ)),
      coeff_contract (by decide : (2 : ℕ) ≠ 0)]
  | succ n =>
    change (expand K 2 (contract 2 p) + X * expand K 2 (contract 2 p.divX)).coeff (n+1) = _
    rw [coeff_add,coeff_X_mul,coeff_expand (by decide : 0 < (2 : ℕ)),
      coeff_expand (by decide : 0 < (2 : ℕ))]
    by_cases hn : n % 2 = 0
    · have h₀ : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hn
      have h₁ : ¬ 2 ∣ n+1 := fun h => by
        have h' := Nat.dvd_iff_mod_eq_zero.mp h
        omega
      rw [ite_eq_right h₁,ite_eq_left h₀,zero_add,coeff_contract (by decide : (2 : ℕ) ≠ 0),coeff_divX]
      rw [show n/2*2 = n by omega]
    · have h₀ : ¬ 2 ∣ n := fun h => hn (Nat.dvd_iff_mod_eq_zero.mp h)
      have h₁ : 2 ∣ n+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      rw [ite_eq_left h₁,ite_eq_right h₀,add_zero,coeff_contract (by decide : (2 : ℕ) ≠ 0)]
      rw [show (n+1)/2*2 = n+1 by omega]

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleOppositeEven : Polynomial K :=
  contract 2 ((originalCobleEulerAllBranchPolynomial K)^2)

def originalCobleOppositeOdd : Polynomial K :=
  contract 2 (((originalCobleEulerAllBranchPolynomial K)^2).divX)

def originalCobleOppositeP2 : Polynomial K :=
  ∏ i : ActualE0BranchIndex, (X - C ((originalCobleEulerAllBranchParameter K i)^2))

theorem originalCobleOpposite_parity (y : K) :
    ((originalCobleEulerAllBranchPolynomial K).eval y)^2 =
      (originalCobleOppositeEven K).eval (y^2) + y*(originalCobleOppositeOdd K).eval (y^2) := by
  have h := congrArg (fun p : Polynomial K => p.eval y)
    (expand_contract_parity ((originalCobleEulerAllBranchPolynomial K)^2))
  simpa only [eval_add,eval_mul,eval_X,eval_pow,expand_eval,originalCobleOppositeEven,
    originalCobleOppositeOdd] using h.symm

theorem originalCobleOppositeP2_eval_square (y : K) :
    (originalCobleOppositeP2 K).eval (y^2) =
      (originalCobleEulerAllBranchPolynomial K).eval y *
        (originalCobleEulerAllBranchPolynomial K).eval (-y) := by
  unfold originalCobleOppositeP2 originalCobleEulerAllBranchPolynomial
  simp only [eval_prod,eval_sub,eval_X,eval_C]
  rw [← Finset.prod_mul_distrib]
  let a := originalCobleEulerAllBranchParameter K
  have h : (∏ i : ActualE0BranchIndex, (y-a i)*(-y-a i)) =
      ∏ i : ActualE0BranchIndex, -(y^2-(a i)^2) := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [h,Finset.prod_neg]
  have hcard : (Finset.univ : Finset ActualE0BranchIndex).card = 20 := by decide
  rw [hcard,show (-1 : K)^20 = 1 by norm_num,one_mul]

theorem originalCobleOppositeP2_ne_zero : originalCobleOppositeP2 K ≠ 0 := by
  unfold originalCobleOppositeP2
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _)

theorem originalCobleOpposite_determinant :
    (originalCobleOppositeEven K)^2 - X*(originalCobleOppositeOdd K)^2 =
      (originalCobleOppositeP2 K)^2 := by
  apply expand_injective (R := K) (by decide : 0 < (2 : ℕ))
  apply Polynomial.funext
  intro y
  simp only [expand_eval,eval_sub,eval_mul,eval_pow,eval_X,originalCobleOppositeP2_eval_square]
  have h₀ := originalCobleOpposite_parity K y
  have h₁ := originalCobleOpposite_parity K (-y)
  rw [neg_sq] at h₁
  calc
    _ = ((originalCobleOppositeEven K).eval (y^2) + y*(originalCobleOppositeOdd K).eval (y^2)) *
        ((originalCobleOppositeEven K).eval (y^2) + (-y)*(originalCobleOppositeOdd K).eval (y^2)) := by ring
    _ = _ := by rw [← h₀,← h₁]; ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
