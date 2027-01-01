import EPIPaperICriticalOriginalWeightedNativeTopUnitOrderedJetSquare
import EPILinearEquivCokernelOfSquare

/-! The scheme-specific data are only the actual four linear maps in the
verified ordered jet square. The exact quotients by range are elaborated
by the fixed-module comparison, rather than reopened on the DVR scheme. -/
namespace EPIPaperI.CriticalOriginalRelativeWeightedNativeCokernelPackaging
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeClosedOrderedFatPointCRT
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedFrameDVRLinear
open EPIPaperI.CriticalOriginalProjectiveNativeHomogeneousPullbackScalar
open EPIPaperI.CriticalOriginalBoundedOrderedFatPointEvaluation
open EPILinearEquivCokernelOfSquare
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev actualNativeWeightedUnitCokernelType (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) : Type u :=
  let π := originalRelativeTwoOpenProjection p hp
  let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
  let Q := actualNativeClosedWeightedTwistTarget p hp n D
  letI : Module (Base k) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (originalNativeProjectiveTopCoefficient π)
  letI : Module (Base k) Γ(Q, ⊤) := Module.compHom Γ(Q, ⊤) (originalNativeProjectiveTopCoefficient π)
  linearCokernel (R := Base k) (A := Γ(M, ⊤)) (B := Γ(Q, ⊤))
    (actualWeightedNativeTopUnitDVRLinear p hp n D)

abbrev actualNativeOrderedEvaluationCokernelType (p : Marks k) (n : Fin 10 → ℕ) (D : ℕ) : Type u :=
  let T := ∀ i : Fin 10, Plane k ⧸ sameOrderedFatPointFactor p n i
  letI : Module (Base k) T := Pi.module (Fin 10) (fun i => Plane k ⧸ sameOrderedFatPointFactor p n i) (Base k)
  linearCokernel (R := Base k) (A := planeGrading (Base k) D) (B := T)
    (actualBoundedOrderedFatPointEvaluation p n D)

end
end EPIPaperI.CriticalOriginalRelativeWeightedNativeCokernelPackaging

namespace EPIPaperI.CriticalOriginalWeightedNativeTopUnitOrderedCokernel
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProjectiveNativeHomogeneousPullbackScalar
open EPIPaperI.CriticalOriginalProperRelativeClosedOrderedFatPointCRT
open scoped AlgebraicGeometry
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedFrameDVRLinear
open EPIPaperI.CriticalOriginalProperRelativeAmbientNativeH0DVRLinear
open EPIPaperI.CriticalOriginalBoundedOrderedFatPointEvaluation
open EPIPaperI.CriticalOriginalRelativeWeightedNativeCokernelPackaging
open EPILinearEquivCokernelOfSquare
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

/-- The type is inferred from the generic quotient construction, so the
concrete quotient module instances are not re-synthesized in a return
type. The independent audit identifies both actual range quotients. -/
def actualWeightedNativeTopUnitOrderedCokernel (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) :=
  let π := originalRelativeTwoOpenProjection p hp
  let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
  let Q := actualNativeClosedWeightedTwistTarget p hp n D
  let T := ∀ i : Fin 10, Plane k ⧸ sameOrderedFatPointFactor p n i
  let P := planeGrading (Base k) D
  letI : Module (Base k) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (originalNativeProjectiveTopCoefficient π)
  letI : Module (Base k) Γ(Q, ⊤) := Module.compHom Γ(Q, ⊤) (originalNativeProjectiveTopCoefficient π)
  letI : Module (Base k) T := Pi.module (Fin 10) (fun i => Plane k ⧸ sameOrderedFatPointFactor p n i) (Base k)
  let f : Γ(M, ⊤) →ₗ[Base k] Γ(Q, ⊤) := actualWeightedNativeTopUnitDVRLinear p hp n D
  let g : P →ₗ[Base k] T := actualBoundedOrderedFatPointEvaluation p n D
  let a : P ≃ₗ[Base k] Γ(M, ⊤) := actualAmbientNativeDVRLinearEquiv p hp D
  let b : Γ(Q, ⊤) ≃ₗ[Base k] T := actualWeightedClosedTopToOrderedFatPoint p hp n D
  let h : ∀ s : Γ(M, ⊤), b (f s) = g (a.symm s) := fun s => by
    have ht : b (f (a (a.symm s))) = g (a.symm s) :=
      actual_original_weighted_native_ordered_jet_square p hp n (a.symm s)
    rw [a.apply_symm_apply s] at ht
    exact ht
  linearCokernelEquivOfSquare (R := Base k) (A := Γ(M, ⊤)) (B := Γ(Q, ⊤))
    (C := P) (D := T) f g a.symm b h

end
end EPIPaperI.CriticalOriginalWeightedNativeTopUnitOrderedCokernel
