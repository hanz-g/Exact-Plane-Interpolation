import EPIPaperICriticalOriginalRelativeIntegralHasseSemilinearSquare
import EPILinearEquivCokernelOfSquare

/-! The integral ordered fat-point evaluation quotient in the exact Hasse
coordinates; this right-hand half is independent of the native Γ map. -/
namespace EPIPaperI.CriticalOriginalOrderedFatPointCokernelToHasse
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalBoundedOrderedFatPointEvaluation
open EPIPaperI.CriticalOriginalRelativeMarkedHasseRowOrder
open EPIPaperI.CriticalOriginalRelativeIntegralHasseSemilinearSquare
open EPILinearEquivCokernelOfSquare
set_option autoImplicit false
noncomputable section
universe u
/-- Fixed-module quotient construction for a change of target coordinates.
The destination map is *definitionally* the postcomposition, so no
separate elaboration of a four-map square is required at the call site. -/
private def cokernelPostcompose
    {R A B C : Type u} [Ring R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (b : B ≃ₗ[R] C) :
    linearCokernel f ≃ₗ[R] linearCokernel (b.toLinearMap.comp f) :=
  Submodule.Quotient.equiv _ _ b (LinearMap.range_comp f b.toLinearMap).symm

variable {k : Type u} [Field k]
open EPIPaperI.CriticalOriginalProperRelativeClosedOrderedFatPointCRT

def actualOrderedFatPointCokernelToHasse (p : Marks k) (n : Fin 10 → ℕ) (D : ℕ) :=
  let P := planeGrading (Base k) D
  let T := ∀ i : Fin 10, Plane k ⧸ sameOrderedFatPointFactor p n i
  let H := BiranII.Targets (Base k) n
  letI : Module (Base k) T :=
    Pi.module (Fin 10) (fun i => Plane k ⧸ sameOrderedFatPointFactor p n i) (Base k)
  let f : P →ₗ[Base k] T := actualBoundedOrderedFatPointEvaluation p n D
  let b : T ≃ₗ[Base k] H := actualOrderedFatPointOriginalHasseTargets p n
  cokernelPostcompose (R := Base k) (A := P) (B := T) (C := H) f b

end
end EPIPaperI.CriticalOriginalOrderedFatPointCokernelToHasse
