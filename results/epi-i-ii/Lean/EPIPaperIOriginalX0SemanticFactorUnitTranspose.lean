import EPIPaperIOriginalX0SemanticPulledFactorization

/-! Isolate the canonical ringed-site unit transpose at the same actual open factor. -/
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

theorem actualOpenFactorUnit_transpose :
    (pullbackPushforwardAdjunction (originalOpenFactor π)).homEquiv
      (chartUnit K) (chartO π) (unitArrow (originalOpenFactor π)) = chartFactorUnit π := by
  let f := originalOpenFactor π
  let _ : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    (pullbackPushforwardAdjunction f).isRightAdjoint
  let φ := f.toRingCatSheafHom
  change (SheafOfModules.pullbackPushforwardAdjunction.{u} φ).homEquiv
      (chartUnit K) (chartO π) (SheafOfModules.pullbackObjUnitToUnit φ) =
        SheafOfModules.unitToPushforwardObjUnit φ
  exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ

end
end EPIPaperI.OriginalX0SemanticPulledGenerator
