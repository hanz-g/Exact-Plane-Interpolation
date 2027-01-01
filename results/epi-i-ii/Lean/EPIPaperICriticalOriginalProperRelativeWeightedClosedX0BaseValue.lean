import EPIPaperICriticalOriginalProperRelativeWeightedHomogeneousNativeUnitX0

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.CriticalOriginalProperRelativeWeightedClosedX0BaseValue
open EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitX0
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open EPIPaperI.CriticalProperRelativeNativeX0RestrictionScalar
open EPIPaperI.CriticalProperRelativeNativePulledFrameCoordinate
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
open EPIPaperI.CriticalProperRelativeNativeX0RestrictionComponent
open EPIPaperI.CriticalOriginalProperWeightedClosedAdjunctionComponents

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_closed_base_frame_X0_value (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    (D : ℕ) (s : Γ(Twist (Base k) (D : ℤ), XZeroOpen (Base k))) :
    let U := XZeroOpen (Base k)
    let T := U.ι ⁻¹ᵁ U
    let f := original_weighted_closed_factors_to_X0 p hp n
    let B := nativeClosedBaseAdj p hp n
    let c := (original_X0_native_pulled_frame f D).hom.app (f ⁻¹ᵁ T)
    c.hom (((B.unit.app (Twist (Base k) (D : ℤ))).app U).hom s) =
      (f.app T).hom ((chartFrameIso (Base k) D).hom.app T
        (original_X0_restrict_unit_section (Base k) D s)) := by
  let U := XZeroOpen (Base k)
  let T := U.ι ⁻¹ᵁ U
  let f := original_weighted_closed_factors_to_X0 p hp n
  let c := (original_X0_native_pulled_frame f D).hom.app (f ⁻¹ᵁ T)
  let t : Γ(chartTwist (Base k) D, T) := original_X0_restrict_unit_section (Base k) D s
  have h := actual_weighted_closed_base_composite_app_X0 p hp n D s
  exact (congrArg c.hom h).trans (original_X0_native_pulled_frame_unit_value f D T t)

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedClosedX0BaseValue
