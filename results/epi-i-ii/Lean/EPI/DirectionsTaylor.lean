import EPI.DirectionsCounts

/-! On the plane, the two frame arcs really are the affine lines.
Thus the actual Taylor rows agree with translated polynomial coefficients. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane
namespace Taylor
variable [CharZero K] (p w : K × K)

open Polynomial in
theorem line (f : planeRing K) (a : K)
    (h : direction (frame K) w f = algebraMap K _ a) :
    chartMove (frame K) (affineEvaluation p) w f =
      (↑(Polynomial.X * Polynomial.C a + Polynomial.C (affineEvaluation p f) : Polynomial K) : PowerSeries K) := by
  apply PowerSeries.ext
  intro j
  rw [chartMove,exp_coeff,Polynomial.coeff_coe]
  match j with
  | 0 => simp
  | 1 => simp [h]
  | j+2 =>
    rw [pow_succ,mul_apply_eq_comp,h,pow_succ,mul_apply_eq_comp,
      derivation_constant _ (direction_rule _ _)]
    simp

theorem lineX :
    chartMove (frame K) (affineEvaluation p) w (xMinus 0) =
      (↑(Polynomial.X * Polynomial.C w.1 + Polynomial.C p.1 : Polynomial K) : PowerSeries K) := by
  have a : affineEvaluation p (xMinus 0) = p.1 := sub_zero _
  rw [line p w _ w.1,a]
  rw [← (frame_axes K).1]
  simp [direction,(frame K).xx,(frame K).yx,Algebra.smul_def]

theorem lineY :
    chartMove (frame K) (affineEvaluation p) w (yMinus 0) =
      (↑(Polynomial.X * Polynomial.C w.2 + Polynomial.C p.2 : Polynomial K) : PowerSeries K) := by
  have a : affineEvaluation p (yMinus 0) = p.2 := sub_zero _
  rw [line p w _ w.2,a]
  rw [← (frame_axes K).2]
  simp [direction,(frame K).xy,(frame K).yy,Algebra.smul_def]

theorem monomial (m n j : ℕ) :
    chartTaylor (frame K) (affineEvaluation p) j (xMinus 0 ^ m * yMinus 0 ^ n) =
    deltaJet p m n j := by
  apply sub_eq_zero.mp
  rw [hom_zero_iff]
  intro z
  change valueMap K j z (_ - _) = 0
  rw [map_sub,sub_eq_zero]
  change homValue _ _ = homValue _ _
  rw [← chart_binomial,← deltaJet_line,map_mul,map_pow,map_pow,lineX,lineY,
    ← Polynomial.coe_pow,← Polynomial.coe_pow,← Polynomial.coe_mul,Polynomial.coeff_coe]
  rfl

end Taylor

end
end EPI.Quartet
