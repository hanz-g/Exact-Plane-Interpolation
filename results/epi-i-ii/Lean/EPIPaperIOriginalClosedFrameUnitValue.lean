import EPIPaperIOriginalClosedFrameFactorCoordinate
import EPIPaperIOriginalBaseAdjunctFrameValue

/-! Evaluation on the same closed inverse-image chart. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
namespace EPIPaperI.OriginalClosedFrameUnitValue
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalX0BaseFrameModule EPIPaperI.OriginalBaseAdjunctFrameValue
open EPIPaperI.OriginalClosedFrameFactorCoordinate
universe u
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData)

abbrev actualClosedPullback (D : ℕ) := (pullback J.subschemeι).obj (pulledTwist π D)
abbrev restrictedClosedOpen := (V π J).ι ⁻¹ᵁ V π J

private theorem base_one (D : ℕ) :
    (baseCoordinateAdjunct π J D).app (originalOpen K) (x₀Frame K D) =
      (1 : Γ((V π J).toScheme, (closedToBaseOpen π J) ⁻¹ᵁ
        ((originalOpen K).ι ⁻¹ᵁ originalOpen K))) := by
  let U := originalOpen K
  let T := U.ι ⁻¹ᵁ U
  let L := planeTwist (K := K) D
  let f := closedToBaseOpen π J
  let A := restrictAdjunction U.ι
  let N := (pushforward f).obj (closedOpenUnit π J)
  let c : chartUnit K ⟶ N := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have h := congrArg (fun g : L ⟶ (pushforward U.ι).obj N => g.app U (x₀Frame K D))
    (A.homEquiv_unit L N (chartCoefficient K D ≫ c))
  refine h.trans ?_
  refine (congrArg (fun z : Γ(U.toScheme, T) => c.app T z)
    (baseFrame_unit_value (K := K) D)).trans ?_
  exact (SheafOfModules.unitToPushforwardObjUnit_val_app_apply f.toRingCatSheafHom
    (X := op T) 1).trans (map_one (f.app T).hom)

theorem closedModuleCoordinate_raw_frame (D : ℕ) :
    (closedModuleCoordinate π J D).app (restrictedClosedOpen π J)
      (((restrictAdjunction (V π J).ι).unit.app (actualClosedPullback π J D)).app (V π J)
        (((pullbackPushforwardAdjunction J.subschemeι).unit.app (pulledTwist π D)).app
          (chartPreimage π) (pulledX₀Frame π D))) =
    (1 : Γ((V π J).toScheme, restrictedClosedOpen π J)) := by
  let U := originalOpen K
  let L := planeTwist (K := K) D
  let O := closedOpenUnit π J
  let C := closedModuleCoordinate π J D
  let N := closedRestrictedTwist π J D
  let B := pullbackPushforwardAdjunction J.subschemeι
  let A := restrictAdjunction (V π J).ι
  let P := pullbackPushforwardAdjunction π
  have h₁ := congrArg (fun g : L ⟶ (rightClosed π J).obj N => g.app U (x₀Frame K D))
    (Adjunction.comp_unit_app P (B.comp A) L)
  have h₂ := congrArg (fun g : pulledTwist π D ⟶
      (pushforward (V π J).ι ⋙ pushforward J.subschemeι).obj N =>
        g.app (chartPreimage π) (pulledX₀Frame π D))
    (Adjunction.comp_unit_app B A (pulledTwist π D))
  have he := congrArg (fun g : L ⟶ (rightClosed π J).obj O => g.app U (x₀Frame K D))
    (closedModuleCoordinate_unit π J D)
  have heval := congrArg (fun z => C.app (restrictedClosedOpen π J) z) (h₁.trans h₂)
  refine heval.symm.trans (he.trans ?_)
  change ((rightComparison π J).hom.app O).app U
    ((baseCoordinateAdjunct π J D).app U (x₀Frame K D)) = _
  rw [base_one, rightComparison_app]
  exact map_one (((V π J).toScheme.presheaf.map _).hom)

end
end EPIPaperI.OriginalClosedFrameUnitValue
