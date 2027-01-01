import EPIPaperICriticalOriginalProperRelativeWeightedHomogeneousNativeUnitX0

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.CriticalOriginalProperRelativeWeightedClosedX0UpstairsValue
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

theorem actual_original_closed_upstairs_frame_X0_value (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    (D : ℕ) (s : Γ(Twist (Base k) (D : ℤ), XZeroOpen (Base k))) :
    let π := originalRelativeTwoOpenProjection p hp
    let J := actualWeightedOnProperRelative p hp n
    let i := J.subschemeι
    let L := Twist (Base k) (D : ℤ)
    let M := (Scheme.Modules.pullback π).obj L
    let U := XZeroOpen (Base k)
    let T := U.ι ⁻¹ᵁ U
    let f := original_weighted_closed_factors_to_X0 p hp n
    let N := nativeUnit J.subscheme
    let B := nativeClosedBaseAdj p hp n
    let c := (original_X0_native_pulled_frame f D).hom.app (f ⁻¹ᵁ T)
    ((actual_proper_closed_twist_frame p hp n D).hom.app (i ⁻¹ᵁ (π ⁻¹ᵁ U))).hom
      ((((pullbackPushforwardAdjunction i).unit.app M).app (π ⁻¹ᵁ U)).hom
        ((((pullbackPushforwardAdjunction π).unit.app L).app U).hom s)) =
      (((actual_closed_right_comparison p hp n).hom.app N).app U).hom
        (c.hom (((B.unit.app L).app U).hom s)) := by
  let U := XZeroOpen (Base k)
  let π := originalRelativeTwoOpenProjection p hp
  let J := actualWeightedOnProperRelative p hp n
  let L := Twist (Base k) (D : ℤ)
  let e := (actual_proper_closed_twist_frame p hp n D).hom.app (J.subschemeι ⁻¹ᵁ (π ⁻¹ᵁ U))
  have h := actual_weighted_closed_upstairs_composite_app_X0 p hp n L s
  exact (congrArg e.hom h).symm.trans (actual_proper_closed_twist_frame_unit_app_X0 p hp n D s)

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedClosedX0UpstairsValue
