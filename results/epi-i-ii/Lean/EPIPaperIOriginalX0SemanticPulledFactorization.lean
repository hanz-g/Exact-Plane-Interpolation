import EPIPaperIOriginalX0PulledFrameMate

/-! Definitional hom factorization of the actual pulled chart iso (no section calculations). -/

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

abbrev chartO : (W π).toScheme.Modules :=
  SheafOfModules.unit (W π).toScheme.ringCatSheaf

abbrev planeL (D : ℕ) := Proj.twistingSheaf (grade K) (D : ℤ)

def unitArrow {S T : Scheme.{u}} (f : S ⟶ T) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit T.ringCatSheaf) ⟶
      (SheafOfModules.unit S.ringCatSheaf : S.Modules) := by
  let _ : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint := by
    change (Scheme.Modules.pushforward f).IsRightAdjoint
    exact (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom

abbrev chartFactorUnit : chartUnit K ⟶ (pushforward (originalOpenFactor π)).obj (chartO π) :=
  SheafOfModules.unitToPushforwardObjUnit (originalOpenFactor π).toRingCatSheafHom

def semanticBaseAdjunct (D : ℕ) : planeL (K := K) D ⟶ (baseRight π).obj (chartO π) :=
  (restrictAdjunction (originalOpen K).ι).homEquiv _ _
    (chartCoefficient K D ≫ chartFactorUnit π)

/-- The coefficient leg in the same original chart isomorphism. -/
abbrev pulledChartCoefficientLeg (D : ℕ) :
    (Scheme.Modules.pullback (originalOpenFactor π)).obj
      ((planeL (K := K) D).restrict (originalOpen K).ι) ⟶ chartO π :=
  (Scheme.Modules.pullback (originalOpenFactor π)).map (chartCoefficient K D) ≫
    unitArrow (originalOpenFactor π)

/-- Isolate the definitional fold of the two actual asIso homs. -/
theorem actualPulledFrame_hom_factorization (D : ℕ) :
    (actualPulledX₀FrameIso π D).hom =
      (originalOpenPullbackComparison π).hom.app (planeL (K := K) D) ≫
        pulledChartCoefficientLeg π D := by
  rfl

end
end EPIPaperI.OriginalX0SemanticPulledGenerator
