import EPIPaperICriticalOriginalRelativeXZeroPowerClosedScalarOne
import EPIPaperICriticalOriginalProperRelativeWeightedClosedX0BaseValue

namespace EPIPaperI.CriticalOriginalRelativeXZeroPowerLocalFrameOne
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitX0
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open EPIPaperI.CriticalProperRelativeNativePulledFrameCoordinate
open EPIPaperI.CriticalProperRelativeNativeX0RestrictionScalar
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedX0BaseValue
open EPIPaperI.CriticalOriginalRelativeXZeroPowerClosedScalarOne
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual distinguished chart coefficient of the original X₀ power is 1. -/
theorem original_XZeroPower_chart_coefficient_one (D : ℕ) :
    xZeroScalar (Base k) (originalXZeroPower D) =
      (1 : Γ(Proj (planeGrading (Base k)), XZeroOpen (Base k))) := by
  let H := originalXZeroPower (k := k) D
  have hEval : TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val = 1 := by
    change TauCeti.dehomogenize (R := Base k) (0 : Fin 3) (xZero (Base k) ^ D) = 1
    rw [map_pow, dehom_xZero, one_pow]
  have hAway : normalizedHomogeneous (Base k) H = 1 :=
    (xZeroDehom_bijective (Base k)).injective
      ((xZeroDehom_normalizedHomogeneous (Base k) H).trans
        (hEval.trans (map_one (xZeroDehom (Base k))).symm))
  exact (congrArg (Proj.awayToSection (planeGrading (Base k)) (xZero (Base k))).hom
    hAway).trans (map_one _)

/-- The base adjunction composite followed by the true closed framed map
takes the actual original X₀ power to structural 1 on its native preimage. -/
theorem actual_XZeroPower_closed_X0_base_frame_one (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) :
    let U := XZeroOpen (Base k)
    let T := U.ι ⁻¹ᵁ U
    let H := originalXZeroPower (k := k) D
    let f := original_weighted_closed_factors_to_X0 p hp n
    let B := nativeClosedBaseAdj p hp n
    let c := (original_X0_native_pulled_frame f D).hom.app (f ⁻¹ᵁ T)
    c.hom (((B.unit.app (Twist (Base k) (D : ℤ))).app U).hom
      (actual_X0_homogeneous_restriction H)) =
      (1 : Γ((actualWeightedOnProperRelative p hp n).subscheme, f ⁻¹ᵁ T)) := by
  let U := XZeroOpen (Base k)
  let T := U.ι ⁻¹ᵁ U
  let H := originalXZeroPower (k := k) D
  let f := original_weighted_closed_factors_to_X0 p hp n
  let a := (f.app T).hom
  let b := (U.ι.app U).hom
  have h1 := actual_original_closed_base_frame_X0_value p hp n D
    (actual_X0_homogeneous_restriction H)
  have h2 := original_X0_restrict_unit_homogeneous_scalar (Base k) H
  have h3 : a (b (xZeroScalar (Base k) H)) = 1 :=
    (congrArg (fun z => a (b z)) (original_XZeroPower_chart_coefficient_one (k := k) D)).trans
      ((congrArg a (map_one b)).trans (map_one a))
  exact h1.trans ((congrArg a h2).trans h3)

end
end EPIPaperI.CriticalOriginalRelativeXZeroPowerLocalFrameOne
