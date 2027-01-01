import EPIPaperISexticOriginalCobleOppositeParity
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Literal original leading graph scalars of (13.5). The derivative
of P(y)^2=A(y²)+yB₁(y²) at a genuine branch gives the first ζ correction
without a second separately chosen square-root expansion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev A := originalCobleOppositeEven K
private abbrev B := originalCobleOppositeOdd K

def originalCobleOppositeLeadingGraphC (i : ActualE0BranchIndex) : K :=
  ((P K).eval (-a K i) / (2*a K i*(P K).derivative.eval (a K i)))^2

theorem original_Coble_branch_P20_eval_zero (i : ActualE0BranchIndex) :
    (P K).eval (a K i) = 0 := by
  unfold P originalCobleEulerAllBranchPolynomial
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self]

theorem original_Coble_even_odd_polynomial_identity :
    (P K)^2 = (A K).comp (Polynomial.X^2) + Polynomial.X*(B K).comp (Polynomial.X^2) := by
  apply Polynomial.funext
  intro y
  simpa only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X]
    using originalCobleOpposite_parity K y

theorem original_Coble_opposite_graph_leading_derivative_factors (i : ActualE0BranchIndex) :
    let y := a K i
    let p := (P K).derivative.eval y
    let c := originalCobleOppositeLeadingGraphC K i
    ((A K).derivative.eval (y^2) + y*(B K).derivative.eval (y^2) = p^2*c) ∧
    (y*((A K).derivative.eval (y^2) + y*(B K).derivative.eval (y^2)) +
      (B K).eval (y^2) = -y*(p^2*c)) := by
  let y := a K i
  let p := (P K).derivative.eval y
  let R := (P K).eval (-y)
  let U := (A K).derivative.eval (y^2)
  let V := (B K).derivative.eval (y^2)
  let W := (B K).eval (y^2)
  have hy : y ≠ 0 :=
    EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  have hp : p ≠ 0 := originalCobleEulerAllBranchPolynomial_derivative_eval_ne_zero K i
  have hPzero : (P K).eval y = 0 := original_Coble_branch_P20_eval_zero K i
  have hP₀ := originalCobleOpposite_parity K y
  have hP₁ := originalCobleOpposite_parity K (-y)
  rw [hPzero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hP₀
  rw [neg_sq] at hP₁
  have hB : (2*y)*W = -R^2 := by
    change 2*y*(B K).eval (y^2) = -((P K).eval (-y))^2
    linear_combination hP₁-hP₀
  have hDeriv := congrArg (fun p : Polynomial K => p.derivative.eval y)
    (original_Coble_even_odd_polynomial_identity K)
  have hD : 0 = (2*y)*U + (W + y*((2*y)*V)) := by
    simpa [U,V,W,Polynomial.derivative_pow,Polynomial.derivative_add,Polynomial.derivative_mul,
      Polynomial.derivative_comp,Polynomial.derivative_X,hPzero] using hDeriv
  have hD' : (2*y)*(U+y*V) = -W := by
    linear_combination -hD
  have hN : (U+y*V)*(2*y)^2 = R^2 := by
    calc
      _ = (2*y)*((2*y)*(U+y*V)) := by ring
      _ = (2*y)*(-W) := congrArg ((2*y)*·) hD'
      _ = R^2 := by rw [mul_neg,hB,neg_neg]
  have hU : U+y*V = p^2*originalCobleOppositeLeadingGraphC K i := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero hy))
    rw [hN]
    unfold originalCobleOppositeLeadingGraphC
    change R^2 = (p^2*(R/(2*y*p))^2)*(2*y)^2
    field_simp [hp,hy]
  have hW : W = -(2*y)*(U+y*V) := by
    rw [neg_mul,hD',neg_neg]
  change (U+y*V = p^2*originalCobleOppositeLeadingGraphC K i) ∧
    (y*(U+y*V)+W = -y*(p^2*originalCobleOppositeLeadingGraphC K i))
  refine ⟨hU,?_⟩
  rw [hW,← hU]
  ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
