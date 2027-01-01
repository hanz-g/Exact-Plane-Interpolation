import EPIAdjunctionCompMateProof
import EPIPaperIOriginalX0SemanticFactorUnitTranspose

/-! Instantiate the two already certified actual squares, keeping proof algebra generic. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0SemanticPulledGenerator

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
open EPIPaperI.OriginalX0BaseFrameModule
open EPIPaperI.OriginalX0PulledFrameIso EPIPaperI.OriginalX0PulledFrameMate

universe u
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K)

theorem actualPulledFrame_transpose (D : ℕ) :
    (upstairsAdj π).homEquiv (planeL (K := K) D) (chartO π) (actualPulledX₀FrameIso π D).hom =
      semanticBaseAdjunct π D ≫ (originalOpenRightComparison π).hom.app (chartO π) := by
  let f := originalOpenFactor π
  let L := planeL (K := K) D
  let O := chartO π
  let k := pulledChartCoefficientLeg π D
  have h := EPI.AdjunctionProofSteps.transpose_of_comp_mate
    (restrictAdjunction (originalOpen K).ι) (pullbackPushforwardAdjunction f) (upstairsAdj π)
    L (chartUnit K) O ((originalOpenPullbackComparison π).hom.app L)
    (actualPulledX₀FrameIso π D).hom (chartCoefficient K D) (unitArrow f) (chartFactorUnit π)
    ((originalOpenRightComparison π).hom.app O)
    (actualPulledFrame_hom_factorization π D) (originalOpenMate_homEquiv π L O k)
    (actualOpenFactorUnit_transpose π)
  exact h

end
end EPIPaperI.OriginalX0SemanticPulledGenerator
