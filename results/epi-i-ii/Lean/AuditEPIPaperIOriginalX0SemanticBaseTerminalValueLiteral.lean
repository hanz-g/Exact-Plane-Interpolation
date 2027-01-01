import EPIPaperIOriginalX0SemanticBaseTerminalValue

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0SemanticPulledGenerator.SplitLiteral

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
open EPIPaperI.OriginalX0BaseFrameModule
open EPIPaperI.OriginalX0PulledFrameIso EPIPaperI.OriginalX0PulledFrameMate

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem same_actual_base_value_is_one
    {K : Type u} [Field K] {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (D : ℕ) :
    let U := originalOpen K
    let f := originalOpenFactor π
    let L := Proj.twistingSheaf (grade K) (D : ℤ)
    (((restrictAdjunction U.ι).homEquiv L ((pushforward f).obj (chartO π))
      (chartCoefficient K D ≫ chartFactorUnit π))).app U (x₀Frame K D) =
        (1 : Γ((W π).toScheme, f ⁻¹ᵁ (U.ι ⁻¹ᵁ U))) :=
  semanticBaseAdjunct_frame_one π D

end EPIPaperI.OriginalX0SemanticPulledGenerator.SplitLiteral
