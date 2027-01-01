import EPIPaperISexticOriginalCobleDVRSecondEiWeightedOrderEveryChart
import EPIPaperISexticOriginalCobleOriginalCubicSquareOnOldGammaExceptionalUnion

/-! Discharge the explicit eZ input of the actual every-chart
weighted-order induction by the proved SAME original cubic F/C²
frame on the actual Γ∪E_i. No new choice of model or line bundle. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem original_coble_actual_extending_weighted_order_on_every_chart_with_its_own_cubic
    (i : Fin 10) (d q varpi t : ℕ) (hd : d = varpi+6*q)
    (m : originalCobleDVRSecondExtendingSource K v t ⟶ originalCobleDVRSecondExtendingTarget K v d q)
    (r : OriginalCobleActualEiWeightedFramedChart K v i d q t) :
    originalCobleActualEiWeightedLocalCoefficient K v i d q t m r ∈
      weightIdeal r.chart.radius r.chart.oldEquation t := by
  obtain ⟨_,_,_,_,_,_,_,_,eZ,_,_⟩ :=
    original_coble_single_cubic_square_trivialises_on_actual_Gamma_union_Ei K i
  exact original_coble_actual_extending_weighted_order_at_least_t_on_every_Ei_chart
    K v i d q varpi t hd eZ m r

end EPIPaperISexticProj.E0AlgebraicSpecialization
