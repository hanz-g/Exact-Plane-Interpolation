import EPIPaperICriticalOriginalRelativeIntegralHasseToGenericAtSites
import EPIPaperICriticalOriginalIntegralOrderedProjectiveJetSemilinear

namespace EPIPaperI.CriticalOriginalRelativeIntegralHasseSemilinearSquare
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalRelativeMarkedHasseRowOrder
open EPIPaperI.CriticalOriginalRelativeIntegralHasseToGenericAtSites
open EPIPaperI.CriticalOriginalBoundedOrderedFatPointEvaluation
open EPIPaperI.CriticalOriginalIntegralOrderedProjectiveJetSemilinear
set_option autoImplicit false
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K]

/-- The actual integral linear map after identifying its ordered quotient
target with the original labelled row spaces. -/
def actualIntegralOrderedHasseEvaluation (p : Marks k) (n : Fin 10 → ℕ) (D : ℕ) :
    planeGrading (Base k) D →ₗ[Base k] BiranII.Targets (Base k) n :=
  (actualOrderedFatPointOriginalHasseTargets p n).toLinearMap.comp
    (actualBoundedOrderedFatPointEvaluation p n D)

/-- Only entrywise coefficient extension, in exactly the native order. -/
def originalHasseTargetCoefficientMap (e : Base k →+* K) (n : Fin 10 → ℕ) :
    BiranII.Targets (Base k) n →ₛₗ[e] BiranII.Targets K n where
  toFun a i j b := e (a i j b)
  map_add' a d := by
    funext i j b
    exact map_add e (a i j b) (d i j b)
  map_smul' r a := by
    funext i j b
    exact map_mul e r (a i j b)

theorem actual_original_integral_Hasse_semilinear_square
    (e : Base k →+* K) (p : Marks k) (n : Fin 10 → ℕ) (D : ℕ) :
    (originalHasseTargetCoefficientMap e n).comp (actualIntegralOrderedHasseEvaluation p n D) =
      originalIntegralOrderedProjectiveJet e p n D := by
  apply LinearMap.ext
  intro H
  funext i j a
  exact actual_original_integral_Hasse_entry_to_generic_atSites e p n H i j a

end
end EPIPaperI.CriticalOriginalRelativeIntegralHasseSemilinearSquare
