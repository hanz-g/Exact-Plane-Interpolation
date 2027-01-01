import EPIPaperISexticActualChart
import EPIPaperISexticRationalInverse

/-! Paper I §13.6: same actual B/A,C/A scheme chart, bound to RatFunc. This cuts precisely the
field/local part; the global and marked specialization are other consumers. -/
noncomputable section
namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]

def literalRatPointSource : SrcA K →+* RatFunc K :=
  paramAtA (algebraMap K (RatFunc K)) (isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero)

def literalRatPointTarget : Tgt0 K →+* RatFunc K :=
  (literalRatPointSource K).comp (chartPullback K)

theorem literalRatPointTarget_Y1 :
    literalRatPointTarget K (planeRatio K 1) = EPIPaperISexticRational.f K := by
  change literalRatPointSource K (chartPullback K (planeRatio K 1)) = _
  rw [chartPullback_Y1]
  exact read_actual_BA (algebraMap K (RatFunc K)) (EPIPaperISexticRational.t_mul_inv K)
    (isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero)

theorem literalRatPointTarget_Y2 :
    literalRatPointTarget K (planeRatio K 2) = EPIPaperISexticRational.g K := by
  change literalRatPointSource K (chartPullback K (planeRatio K 2)) = _
  rw [chartPullback_Y2]
  exact read_actual_CA (algebraMap K (RatFunc K)) (EPIPaperISexticRational.t_mul_inv K)
    (isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero)

theorem literalRatPointTarget_adjoin [CharZero K] :
    IntermediateField.adjoin K
      ({literalRatPointTarget K (planeRatio K 1),literalRatPointTarget K (planeRatio K 2)} :
        Set (RatFunc K)) = ⊤ := by
  rw [literalRatPointTarget_Y1,literalRatPointTarget_Y2]
  exact EPIPaperISexticRational.coordinates_adjoin_top K

end EPIPaperISexticProj
