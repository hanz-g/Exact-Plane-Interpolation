import EPIPaperIOriginalGlobalHomogeneousClosedAtSites
import EPIPaperIOriginalX0ClosedFrameSubopen

/-! Faithfulness follows by evaluating the genuine closed coordinate on the whole chart. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalGlobalAtSitesFrameDischarge

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
open EPIPaperI.ActualPlaneFixedDegreeSection
open EPIPaperI.OriginalChartZeroAffineReesConsumer
open EPIPaperI.OriginalX0FixedDegreeAtSites
open EPIPaperI.OriginalX0PulledSectionNaturality

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData)

open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites
open EPIPaperI.OriginalX0ClosedFrameSubopen EPIPaperI.OriginalClosedFrameFactorCoordinate
open EPIPaperI.OriginalClosedFrameUnitValue
variable {ι : Type*} [Fintype ι]

theorem original_global_closedUnit_zero_iff_atSites_of_comparisons
    (p : ι → K × K) (n : ι → ℕ)
    (e : (preimage₀ π).toScheme ≅ affineRees p)
    (hπ : (affineIntoOriginal π p e) ≫ π = affineπ p ≫ parameterization K)
    (hI : IdealImageCompatibility π p e n J) (hp : Function.Injective p)
    (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y))
    (D : ℕ) (c : BiranII.Lower K (D + 1)) :
    (closedUnit π J D).app (⊤ : Y.Opens) (pulledFixedDegreeSection π D c) = 0 ↔
      BiranII.atSites n p (D + 1) c = 0 := by
  apply original_global_closedUnit_zero_iff_atSites π J p n e hπ hI hp hW D c
  intro a b hab
  let W := V π J
  let v := W.ι
  let G := closedScalarCoordinate π J D
  let t := closedFrameValue π J D
  let _ : IsIso (v.app W) := v.isIso_app W (Scheme.Opens.opensRange_ι W).ge
  have h (x : Γ(J.subscheme, W)) : G.app W (x • t) = (v.app W).hom x := by
    refine (G.app_smul x t).trans ?_
    change (v.app W).hom x * (show Γ(W.toScheme, v ⁻¹ᵁ W) from G.app W t) = _
    have hone : G.app W t = (1 : Γ(W.toScheme, v ⁻¹ᵁ W)) := closedModuleCoordinate_raw_frame π J D
    rw [hone, mul_one]
  apply (ConcreteCategory.bijective_of_isIso (v.app W)).1
  exact (h a).symm.trans ((congrArg (fun z => G.app W z) hab).trans (h b))

end
end EPIPaperI.OriginalGlobalAtSitesFrameDischarge
