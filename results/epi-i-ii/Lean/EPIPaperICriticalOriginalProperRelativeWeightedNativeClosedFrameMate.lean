import EPIPaperICriticalOriginalProperRelativeWeightedNativeClosedFrameData
import EPIPaperICriticalAdjunctionTransportedLeftMateUnit

/-! Only the specialized original closed unit equality. -/
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open EPIPaperI.CriticalProperRelativeBaseCover
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPIPaperI.CriticalProperRelativeNativePulledFrameCoordinate
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedLeftCartesian

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra
variable (p : Marks k) (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)

local notation "J" => actualWeightedOnProperRelative p hp n

theorem actual_proper_closed_twist_frame_unit (D : ℕ) :
    let L := Twist (Base k) (D : ℤ)
    (actualClosedAdj p hp n).unit.app L ≫ (closedNativeRight p hp n).map
      (actual_proper_closed_twist_frame p hp n D).hom =
    (nativeClosedBaseAdj p hp n).unit.app L ≫ (baseNativeRight p hp n).map
      (original_X0_native_pulled_frame (original_weighted_closed_factors_to_X0 p hp n) D).hom ≫
      (actual_closed_right_comparison p hp n).hom.app (nativeUnit (J).subscheme) := by
  let A := actualClosedAdj p hp n
  let B := nativeClosedBaseAdj p hp n
  let R := actual_closed_right_comparison p hp n
  let L := Twist (Base k) (D : ℤ)
  let N := nativeUnit (J).subscheme
  let b : (baseNativeLeft p hp n).obj L ⟶ N :=
    (original_X0_native_pulled_frame (original_weighted_closed_factors_to_X0 p hp n) D).hom
  exact EPIPaperI.CriticalAdjunctionTransportedLeftMateUnit.unit_map_left_mate_postcompose A B R L N b

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
