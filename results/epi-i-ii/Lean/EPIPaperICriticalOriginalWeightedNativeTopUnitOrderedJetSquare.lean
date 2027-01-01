import EPIPaperICriticalOriginalWeightedClosedOrderedCRTDVRLinear
import EPIPaperICriticalOriginalBoundedOrderedFatPointEvaluation
import EPIPaperICriticalOriginalProperRelativeAmbientNativeH0DVRLinear
import EPIPaperICriticalOriginalRelativeWeightedClosedUnitGlobalFrameValue

/-! The native Γ-cokernel of the true original weighted adjunction unit
is linearly equivalent to the original integral bounded evaluation
cokernel. This does not compute first cohomology without ambient H¹
vanishing and exactness of the sheaf sequence. -/
namespace EPIPaperI.CriticalOriginalWeightedNativeTopUnitOrderedCokernel
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeClosedOrderedFatPointCRT
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedFrameDVRLinear
open EPIPaperI.CriticalOriginalProjectiveNativeHomogeneousPullbackScalar
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra
open EPIPaperI.CriticalOriginalRelativeWeightedClosedUnitGlobalFrameValue
open EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitTop
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
open EPIPaperI.CriticalOriginalProperRelativeAmbientNativeH0DVRLinear
open EPIPaperI.CriticalOriginalBoundedOrderedFatPointEvaluation
open EPIPaperI.CriticalOriginalWeightedClosedOrderedCRTDVRLinear

def actualWeightedClosedTopToOrderedFatPoint (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) :
    let Q := actualNativeClosedWeightedTwistTarget p hp n D
    letI : Module (Base k) Γ(Q, ⊤) := Module.compHom Γ(Q, ⊤)
      (originalNativeProjectiveTopCoefficient (originalRelativeTwoOpenProjection p hp))
    Γ(Q, ⊤) ≃ₗ[Base k] (∀ j : Fin 10, Plane k ⧸ sameOrderedFatPointFactor p n j) :=
  (actualWeightedClosedGlobalFrameDVRLinearEquiv p hp n D).trans
    (actualNativeOrderedClosedCRTDVRLinearEquiv p hp n).symm

theorem actual_original_weighted_native_ordered_jet_square (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    {D : ℕ} (H : planeGrading (Base k) D) :
    actualWeightedClosedTopToOrderedFatPoint p hp n D
      (actualWeightedNativeTopUnitDVRLinear p hp n D
        (actualAmbientNativeDVRLinearEquiv p hp D H)) =
      actualBoundedOrderedFatPointEvaluation p n D H := by
  let E := actualNativeOrderedClosedCRTDVRLinearEquiv p hp n
  let F := actualWeightedClosedGlobalFrameDVRLinearEquiv p hp n D
  let q := actualWeightedNativeTopUnitDVRLinear p hp n D
  let a := actualAmbientNativeDVRLinearEquiv p hp D
  let j := actualBoundedOrderedFatPointEvaluation p n D
  change E.symm (F (q (a H))) = j H
  apply (LinearEquiv.symm_apply_eq E).mpr
  have hx : F (q (a H)) = actual_original_closed_homogeneous_scalar p hp n H := by
    exact actual_original_closed_unit_homogeneous_top_exact_value p hp n H
  have hj : E (j H) = actualClosedWeightedOrderedJetCoefficient p hp n (fun i =>
      Ideal.Quotient.mk (sameOrderedFatPointFactor p n i)
        (TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val)) :=
    (actualNativeOrderedClosedCRTDVRLinearEquiv_apply p hp n _).trans
      (congrArg (actualClosedWeightedOrderedJetCoefficient p hp n)
        (funext (actualBoundedOrderedFatPointEvaluation_apply p n H)))
  exact hx.trans ((actual_original_closed_homogeneous_scalar_factors_ordered_fat_points p hp n H).trans hj.symm)

end
end EPIPaperI.CriticalOriginalWeightedNativeTopUnitOrderedCokernel
