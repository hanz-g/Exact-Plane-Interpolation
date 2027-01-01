import EPIPaperIOriginalX0SemanticPulledTranspose
import EPIPaperIOriginalX0PulledSectionNaturality
import EPISchemeActualOpenSelfUnitTop
import EPIPaperIOriginalX0SemanticBaseTerminalValue

/-! Transport the unit value to the original self-preimage through the actual right mate. -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0SemanticPulledGenerator

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
open EPIPaperI.OriginalX0BaseFrameModule
open EPIPaperI.OriginalX0PulledFrameIso EPIPaperI.OriginalX0PulledFrameMate
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalBaseAdjunctFrameValue
open EPI.SchemeActualOpenSelfUnitTop

universe u
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K)

abbrev semanticAtSelfPreimage (D : ℕ) :
    Γ((pulledTwist π D).restrict (W π).ι, selfPreimage (W π)) :=
  ((restrictAdjunction (W π).ι).unit.app (pulledTwist π D)).app (W π) (pulledX₀Frame π D)

theorem actualPulledFrame_semantic_self_one (D : ℕ) :
    (actualPulledX₀FrameIso π D).hom.app (selfPreimage (W π)) (semanticAtSelfPreimage π D) =
      (1 : Γ((W π).toScheme, selfPreimage (W π))) := by
  let U := originalOpen K
  let L := planeL (K := K) D
  let O := chartO π
  let T := (originalOpenFactor π) ⁻¹ᵁ (U.ι ⁻¹ᵁ U)
  let T' := selfPreimage (W π)
  let a := (originalOpenRightComparison π).hom.app O
  let c := (actualPulledX₀FrameIso π D).hom
  let F := x₀Frame K D
  have hv := (congrArg (fun h : L ⟶ (upstairsRight π).obj O => h.app U F)
    (((upstairsAdj π).homEquiv_unit L O c).symm.trans (actualPulledFrame_transpose π D)))
  change c.app T' (((upstairsAdj π).unit.app L).app U F) =
    a.app U ((semanticBaseAdjunct π D).app U F) at hv
  have ht : ((upstairsAdj π).unit.app L).app U F = semanticAtSelfPreimage π D :=
    actualOpenCompositeUnit_app π L U F
  let e := (congrArg (fun f : (W π).toScheme ⟶ originalPlane K => f ⁻¹ᵁ U)
    (originalOpenFactor_comp π)).symm
  have hOne : a.app U (1 : Γ((W π).toScheme, T)) = (1 : Γ((W π).toScheme, T')) :=
    (congrArg (fun h : Γ(O, T) ⟶ Γ(O, T') => h (1 : Γ((W π).toScheme, T)))
      (originalOpenRightComparison_app π O U)).trans
      (map_one (((W π).toScheme.presheaf.map (eqToHom e).op).hom))
  exact (congrArg (fun z => c.app T' z) ht.symm).trans
    (hv.trans ((congrArg (fun z : Γ((W π).toScheme, T) => a.app U z)
      (semanticBaseAdjunct_frame_one π D)).trans hOne))

end
end EPIPaperI.OriginalX0SemanticPulledGenerator
