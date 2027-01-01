import EPIPaperISexticOriginalCobleActualEulerBranchLocalization
import EPIPaperICobleWeightedCommonBranchTopCoefficient

/-! Exact field residue of the actual radial unit on the original
localized polynomial branch: it is the derivative of the original
twenty-factor polynomial, with no arbitrary normalization.
The actual finite plane form A has coefficient a². -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev D := originalCobleActualEulerBranchDenominator K
private abbrev L := originalCobleActualEulerBranchLocalRing K

theorem original_coble_actual_Euler_branch_other_factors_are_derivative
    (i : ActualE0BranchIndex) :
    (originalCobleActualEulerBranchOtherFactors K i).eval (a K i) = (P K).derivative.eval (a K i) := by
  classical
  have hP : P K = (Polynomial.X-Polynomial.C (a K i))*originalCobleActualEulerBranchOtherFactors K i :=
    (Finset.mul_prod_erase Finset.univ (fun j : ActualE0BranchIndex =>
      Polynomial.X-Polynomial.C (a K j)) (Finset.mem_univ i)).symm
  rw [hP,Polynomial.derivative_mul]
  simp

theorem original_coble_actual_Euler_branch_radius_unit_derivative
    (i : ActualE0BranchIndex) (hD : branchPointEval K (a K i) (D K i)≠0)
    (rad : (L K i)ˣ)
    (hR : (↑rad : L K i) = algebraMap (WChartRing K) (L K i)
      (Polynomial.C (originalCobleActualEulerBranchOtherFactors K i))) :
    branchLocalPointEval K (a K i) (D K i) hD ↑rad = (P K).derivative.eval (a K i) := by
  rw [hR,branchLocalPointEval_polynomial]
  change (Polynomial.C (originalCobleActualEulerBranchOtherFactors K i)).eval₂
      (Polynomial.evalRingHom (a K i)) ((a K i)^2) = _
  rw [Polynomial.eval₂_C]
  exact original_coble_actual_Euler_branch_other_factors_are_derivative K i

theorem original_coble_actual_Euler_branch_formA_square
    (i : ActualE0BranchIndex) :
    paramPolynomial (RingHom.id K) (a K i) (formA K) = (a K i)^2 := by
  simp only [formA,map_mul,map_pow,param_X,param_Z,one_pow,mul_one]

end EPIPaperISexticProj.E0AlgebraicSpecialization
