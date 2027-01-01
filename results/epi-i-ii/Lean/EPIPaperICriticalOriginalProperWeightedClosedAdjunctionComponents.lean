import EPIPaperICriticalOriginalProperRelativeWeightedNativeClosedFrameFactor
import EPIPaperICriticalProperRelativeNativeX0RestrictionComponent

/-! Read both genuine original weighted closed adjunction composites at D₊X₀.
The actual closed factor and explicitly typed chart module are used before
applying any comparison of scalar values. -/
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalOriginalProperWeightedClosedAdjunctionComponents
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open EPIPaperI.CriticalProperRelativeNativeX0RestrictionComponent
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport

set_option autoImplicit false
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_weighted_closed_upstairs_composite_app_X0
    (p : Marks k) (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    (L : (PlaneProj (Base k)).Modules) (s : Γ(L, XZeroOpen (Base k))) :
    let U := XZeroOpen (Base k)
    let π := originalRelativeTwoOpenProjection p hp
    let j := (actualWeightedOnProperRelative p hp n).subschemeι
    let M := (Scheme.Modules.pullback π).obj L
    ((((pullbackPushforwardAdjunction π).comp (pullbackPushforwardAdjunction j)).unit.app
      L).app U).hom s =
      (((pullbackPushforwardAdjunction j).unit.app M).app (π ⁻¹ᵁ U)).hom
        ((((pullbackPushforwardAdjunction π).unit.app L).app U).hom s) := by
  let U := XZeroOpen (Base k)
  let π := originalRelativeTwoOpenProjection p hp
  let j := (actualWeightedOnProperRelative p hp n).subschemeι
  let M := (Scheme.Modules.pullback π).obj L
  let N := (Scheme.Modules.pullback j).obj M
  exact congrArg (fun g : L ⟶ (pushforward j ⋙ pushforward π).obj N => (g.app U).hom s)
    (Adjunction.comp_unit_app (pullbackPushforwardAdjunction π) (pullbackPushforwardAdjunction j) L)

theorem actual_weighted_closed_base_composite_app_X0
    (p : Marks k) (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    (D : ℕ) (s : Γ(Twist (Base k) (D : ℤ), XZeroOpen (Base k))) :
    let U := XZeroOpen (Base k)
    let L := Twist (Base k) (D : ℤ)
    let T := U.ι ⁻¹ᵁ U
    let f := EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate.original_weighted_closed_factors_to_X0 p hp n
    ((((restrictAdjunction U.ι).comp (pullbackPushforwardAdjunction f)).unit.app L).app U).hom s =
      (((pullbackPushforwardAdjunction f).unit.app (chartTwist (Base k) D)).app T).hom
        (original_X0_restrict_unit_section (Base k) D s) := by
  let U := XZeroOpen (Base k)
  let L := Twist (Base k) (D : ℤ)
  let f := EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate.original_weighted_closed_factors_to_X0 p hp n
  let N := (Scheme.Modules.pullback f).obj (chartTwist (Base k) D)
  exact congrArg (fun g : L ⟶ (pushforward f ⋙ pushforward U.ι).obj N => (g.app U).hom s)
    (Adjunction.comp_unit_app (restrictAdjunction U.ι) (pullbackPushforwardAdjunction f) L)

end EPIPaperI.CriticalOriginalProperWeightedClosedAdjunctionComponents
