import EPIPaperICriticalOriginalRelativeXZeroPowerLocalFrameOne
import EPIPaperICriticalOriginalRelativeActualRightFramePackaged
import EPIPaperICriticalOriginalProperRelativeWeightedClosedX0UpstairsValue

namespace EPIPaperI.CriticalOriginalRelativeXZeroPowerUpstairsFrameOne
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeNativePulledFrameCoordinate
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitX0
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedX0UpstairsValue
open EPIPaperI.CriticalOriginalRelativeXZeroPowerClosedScalarOne
open EPIPaperI.CriticalOriginalRelativeXZeroPowerLocalFrameOne
open EPIPaperI.CriticalOriginalRelativeActualRightFramePackaged
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The one actual homogeneous section X₀^D gives an upstairs closed
frame value of 1 over the true inverse image of X₀. -/
theorem actual_XZeroPower_upstairs_closed_X0_frame_one (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) :
    let U := XZeroOpen (Base k)
    let π := originalRelativeTwoOpenProjection p hp
    let J := actualWeightedOnProperRelative p hp n
    let i := J.subschemeι
    let L := Twist (Base k) (D : ℤ)
    let M := (Scheme.Modules.pullback π).obj L
    let H := originalXZeroPower (k := k) D
    ((actual_proper_closed_twist_frame p hp n D).hom.app (i ⁻¹ᵁ (π ⁻¹ᵁ U))).hom
      ((((pullbackPushforwardAdjunction i).unit.app M).app (π ⁻¹ᵁ U)).hom
        ((((pullbackPushforwardAdjunction π).unit.app L).app U).hom
          (actual_X0_homogeneous_restriction H))) =
        (1 : Γ(J.subscheme, i ⁻¹ᵁ (π ⁻¹ᵁ U))) := by
  let H := originalXZeroPower (k := k) D
  let T := actualOriginalClosedRightFrameData p hp n
  have h₁ := actual_original_closed_upstairs_frame_X0_value p hp n D
    (actual_X0_homogeneous_restriction H)
  have h₂ := actual_XZeroPower_closed_X0_base_frame_one p hp n D
  exact h₁.trans ((congrArg T.applyOnSections h₂).trans T.one)

end
end EPIPaperI.CriticalOriginalRelativeXZeroPowerUpstairsFrameOne
