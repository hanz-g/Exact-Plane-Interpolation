import EPIPaperISexticOriginalCobleOppositeLeadingGraphScalars
import EPICoblePolynomialBranchLeadingRemainders
import EPIPaperICobleWBranchSeries

/-! Literal determinant factor P₂ on each of the original twenty branches, with its signed
leading coefficient, not merely order one. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.CobleWBranchSeries
open EPI.CoblePolynomialBranchLeadingRemainders
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev P₂ := originalCobleOppositeP2 K
private abbrev f := pointConst K
private abbrev w := branchParameter K
private abbrev θ := branchTheta K

theorem original_Coble_opposite_P2_derivative_at_actual_square (i : ActualE0BranchIndex) :
    (2*a K i)*(P₂ K).derivative.eval ((a K i)^2) =
      (P K).derivative.eval (a K i)*(P K).eval (-a K i) := by
  have hPoly : (P₂ K).comp (Polynomial.X^2) =
      (P K)*(P K).comp (-Polynomial.X) := by
    apply Polynomial.funext
    intro y
    simpa only [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_mul,Polynomial.eval_neg] using originalCobleOppositeP2_eval_square K y
  have hD := congrArg (fun Q : Polynomial K => Q.derivative.eval (a K i)) hPoly
  have hRoot := original_Coble_branch_P20_eval_zero K i
  simpa [Polynomial.derivative_comp,Polynomial.derivative_mul,Polynomial.derivative_sq,hRoot] using hD

theorem original_coble_opposite_branch_P2_leading (i : ActualE0BranchIndex) :
    ∃ r : BranchSeries K, (P₂ K).eval₂ (f K) (branchZ K (a K i)) =
      w K * f K ((P K).derivative.eval (a K i)*(P K).eval (-a K i)) + (w K)^2*r := by
  let x := a K i
  let W := w K
  let T := θ K
  let b := (P₂ K).derivative.eval (x^2)
  let p := (P K).derivative.eval x
  let m := (P K).eval (-x)
  let u := 2*f K x+(1+T)*W
  have hZ : branchZ K x = f K (x^2)+W*u := by
    change (f K x+W)^2+T*W^2 = f K (x^2)+W*(2*f K x+(1+T)*W)
    rw [map_pow]
    ring
  have hRoot : (P₂ K).eval (x^2) = 0 := by
    rw [originalCobleOppositeP2_eval_square,original_Coble_branch_P20_eval_zero,zero_mul]
  obtain ⟨r,hr⟩ := eval₂_linear_remainder (f K) (P₂ K) (f K (x^2)) (W*u)
  simp only [Polynomial.eval₂_at_apply,hRoot,map_zero,zero_add] at hr
  have hD : (2*f K x)*f K b = f K (p*m) := by
    simpa only [map_mul,map_ofNat] using congrArg (f K)
      (original_Coble_opposite_P2_derivative_at_actual_square K i)
  refine ⟨(1+T)*f K b+u^2*r,?_⟩
  change (P₂ K).eval₂ (f K) (branchZ K x) =
    W*f K (p*m)+W^2*((1+T)*f K b+u^2*r)
  rw [hZ,hr,← hD]
  dsimp only [u,b]
  ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
