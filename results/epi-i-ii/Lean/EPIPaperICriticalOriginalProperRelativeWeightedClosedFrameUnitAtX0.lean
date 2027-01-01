import EPIPaperICriticalOriginalProperRelativeWeightedNativeClosedFrameMate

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

local notation "U" => XZeroOpen (Base k)
local notation "π" => originalRelativeTwoOpenProjection p hp
local notation "J" => actualWeightedOnProperRelative p hp n
local notation "i" => Scheme.IdealSheafData.subschemeι (actualWeightedOnProperRelative p hp n)

theorem actual_proper_closed_twist_frame_unit_app_X0 (D : ℕ) (s : Γ(Twist (Base k) (D : ℤ), U)) :
    let L := Twist (Base k) (D : ℤ)
    let f := original_weighted_closed_factors_to_X0 p hp n
    let N := nativeUnit (J).subscheme
    let A := actualClosedAdj p hp n
    let B := nativeClosedBaseAdj p hp n
    let e := (actual_proper_closed_twist_frame p hp n D).hom.app (i ⁻¹ᵁ (π ⁻¹ᵁ U))
    let c := (original_X0_native_pulled_frame f D).hom.app (f ⁻¹ᵁ ((U).ι ⁻¹ᵁ U))
    let r := ((actual_closed_right_comparison p hp n).hom.app N).app U
    e.hom (((A.unit.app L).app U).hom s) =
      r.hom (c.hom (((B.unit.app L).app U).hom s)) := by
  let L := Twist (Base k) (D : ℤ)
  let N := nativeUnit (J).subscheme
  exact congrArg (fun h : L ⟶ (closedNativeRight p hp n).obj N => (h.app U).hom s)
    (actual_proper_closed_twist_frame_unit p hp n D)

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
