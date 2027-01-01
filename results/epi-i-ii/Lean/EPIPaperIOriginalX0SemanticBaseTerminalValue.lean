import EPIPaperIOriginalX0SemanticPulledFactorization
import EPIPaperIOriginalBaseAdjunctFrameValue

/-! Read the same base adjoint at the original X₀ positive frame, before transport. -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0SemanticPulledGenerator

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
open EPIPaperI.OriginalX0BaseFrameModule
open EPIPaperI.OriginalX0PulledFrameIso EPIPaperI.OriginalX0PulledFrameMate
open EPIPaperI.OriginalBaseAdjunctFrameValue

universe u
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K)

theorem semanticBaseAdjunct_frame_one (D : ℕ) :
    let U := originalOpen K
    (semanticBaseAdjunct π D).app U (x₀Frame K D) =
      (1 : Γ((W π).toScheme, (originalOpenFactor π) ⁻¹ᵁ (U.ι ⁻¹ᵁ U))) := by
  let U := originalOpen K
  let L := planeL (K := K) D
  let f := originalOpenFactor π
  let R := restrictAdjunction U.ι
  let N := (pushforward f).obj (chartO π)
  let c : chartUnit K ⟶ N := chartFactorUnit π
  let T := U.ι ⁻¹ᵁ U
  let s := x₀Frame K D
  let F := (R.unit.app L).app U s
  have hv : (semanticBaseAdjunct π D).app U s = c.app T ((chartCoefficient K D).app T F) :=
    congrArg (fun h : L ⟶ (pushforward U.ι).obj N => h.app U s)
      (R.homEquiv_unit L N (chartCoefficient K D ≫ c))
  have hc : c.app T (1 : Γ(U.toScheme, T)) = (f.app T).hom 1 :=
    SheafOfModules.unitToPushforwardObjUnit_val_app_apply f.toRingCatSheafHom (X := op T) 1
  exact hv.trans ((congrArg (fun z : Γ(U.toScheme, T) => c.app T z)
    (baseFrame_unit_value (K := K) D)).trans (hc.trans (map_one (f.app T).hom)))

end
end EPIPaperI.OriginalX0SemanticPulledGenerator
