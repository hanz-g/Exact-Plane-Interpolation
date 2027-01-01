import EPIPaperIOriginalX0SemanticPulledSelfOne

/-! Naturality to true top and inverse value of the same original pulled frame. -/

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

/-- At top of the genuine inverse-image open, inverse(1) is the true pulled frame. -/
theorem actualPulledFrame_inv_top_one (D : ℕ) :
    (actualPulledX₀FrameIso π D).inv.app (⊤ : (W π).toScheme.Opens)
      (1 : Γ((W π).toScheme, ⊤)) =
    sectionOnOpenTop (W π) (pulledTwist π D) (pulledX₀Frame π D) := by
  let j := (W π).ι
  let k := (topToSelf (W π)).op
  let E := actualPulledX₀FrameIso π D
  let t := sectionOnOpenTop (W π) (pulledTwist π D) (pulledX₀Frame π D)
  let s := semanticAtSelfPreimage π D
  let ρ := (((W π).toScheme).presheaf.map k).hom
  have hs : ((pulledTwist π D).restrict j).presheaf.map k s = t :=
    restrictUnit_app_top (W π) (pulledTwist π D) (pulledX₀Frame π D)
  have hn : E.hom.app ⊤ (((pulledTwist π D).restrict j).presheaf.map k s) =
      ρ (E.hom.app (selfPreimage (W π)) s) := E.hom.mapPresheaf.naturality_apply k s
  have hOne : E.hom.app ⊤ t = (1 : Γ((W π).toScheme, ⊤)) :=
    (congrArg (fun z => E.hom.app ⊤ z) hs.symm).trans
      (hn.trans ((congrArg ρ (actualPulledFrame_semantic_self_one π D)).trans (map_one ρ)))
  have hId : E.inv.app ⊤ (E.hom.app ⊤ t) = t :=
    congrArg (fun h : (pulledTwist π D).restrict j ⟶ (pulledTwist π D).restrict j =>
      h.app ⊤ t) E.hom_inv_id
  exact (congrArg (fun z : Γ((W π).toScheme, ⊤) => E.inv.app ⊤ z) hOne.symm).trans hId

end
end EPIPaperI.OriginalX0SemanticPulledGenerator
