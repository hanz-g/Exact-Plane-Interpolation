import EPIPaperISexticActualE0AlgebraicSpecialization
import Mathlib.Algebra.Polynomial.Derivative

/-! The exact numerator and denominator of the nonzero scalar expected
from the normalized old normal coframe, at the *actual* twenty ordered
parameters. This does not identify the coframe as a sheaf isomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped BigOperators Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleEulerAllBranchParameter (i : ActualE0BranchIndex) : K :=
  EPI.Roster.embed K (EPI.Roster.model.branch i)

def originalCobleEulerAllBranchPolynomial : Polynomial K :=
  ∏ i : ActualE0BranchIndex, (Polynomial.X-Polynomial.C (originalCobleEulerAllBranchParameter K i))

theorem originalCobleEulerAllBranchPolynomial_derivative_eval (i : ActualE0BranchIndex) :
    (originalCobleEulerAllBranchPolynomial K).derivative.eval (originalCobleEulerAllBranchParameter K i) =
      ∏ j ∈ Finset.univ.erase i,
        (originalCobleEulerAllBranchParameter K i-originalCobleEulerAllBranchParameter K j) := by
  classical
  let a := originalCobleEulerAllBranchParameter K i
  let f := fun j : ActualE0BranchIndex =>
    Polynomial.X-Polynomial.C (originalCobleEulerAllBranchParameter K j)
  have hp : originalCobleEulerAllBranchPolynomial K =
      f i * ∏ j ∈ Finset.univ.erase i, f j :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
  have he : (f i).eval a = 0 := by
    simp only [f,a,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self]
  have hd : (f i).derivative = 1 := Polynomial.derivative_X_sub_C a
  rw [hp,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_mul,he,hd,Polynomial.eval_one,one_mul,zero_mul,add_zero,Polynomial.eval_prod]
  simp only [f,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]

theorem originalCobleEulerAllBranchPolynomial_derivative_eval_ne_zero (i : ActualE0BranchIndex) :
    (originalCobleEulerAllBranchPolynomial K).derivative.eval
      (originalCobleEulerAllBranchParameter K i) ≠ 0 := by
  rw [originalCobleEulerAllBranchPolynomial_derivative_eval K i]
  exact Finset.prod_ne_zero_iff.mpr (fun j hj =>
    sub_ne_zero.mpr (fun h =>
      (Finset.mem_erase.mp hj).1 ((twenty_squares K (congrArg (fun z : K => z^2) h)).symm)))

/-- In the X/Z coordinate the scalar is A(a)^6/P'(a)^2; the
form A is the literal source form of the actual normalization map. -/
def originalCobleEulerCoframeFieldScale (i : ActualE0BranchIndex) : K :=
  let a := originalCobleEulerAllBranchParameter K i
  (paramPolynomial (RingHom.id K) a (formA K))^6 /
    ((originalCobleEulerAllBranchPolynomial K).derivative.eval a)^2

theorem originalCobleEulerCoframeFieldScale_ne_zero (i : ActualE0BranchIndex) :
    originalCobleEulerCoframeFieldScale K i ≠ 0 := by
  let a := originalCobleEulerAllBranchParameter K i
  have ha : IsUnit a :=
    isUnit_iff_ne_zero.mpr
      (EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i)
  exact div_ne_zero (pow_ne_zero 6 (unitA (RingHom.id K) ha).ne_zero)
    (pow_ne_zero 2 (originalCobleEulerAllBranchPolynomial_derivative_eval_ne_zero K i))

end EPIPaperISexticProj.E0AlgebraicSpecialization
