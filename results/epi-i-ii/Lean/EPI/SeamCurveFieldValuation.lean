import EPI.SeamCommonOpenResult
import TauCeti.AlgebraicGeometry.Birational.AlgHom
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-! Smooth integral proper curves over a field have valuation rings as their local rings. -/
namespace EPI.Incidence.Coble.CurveField
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open TauCeti.AlgebraicGeometry

theorem as_curve (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] : X.IsCurveOver K := by
  apply Scheme.isCurveOver_iff.mpr
  exact ⟨inferInstance,inferInstance,by
    simpa using topologicalKrullDim_eq_of_smoothOfRelativeDimension (n:=1) (X ↘ Spec (.of K))⟩

theorem valuation (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] (x : X) :
    ValuationRing (X.presheaf.stalk x) := by
  have := as_curve K X
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of K))
  have : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    isDiscreteValuationRing_stalk_of_smooth K
  exact Scheme.IsCurveOver.valuationRing_stalk K X x

end
end EPI.Incidence.Coble.CurveField
