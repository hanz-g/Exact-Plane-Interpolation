import EPIPaperIOriginalX0PulledHomogeneous
import EPIPaperIOriginalTwistPullbackBasisDescent
import EPIFoundationAOriginalPolynomialTwistingGlobalSurjectivity

/-! Arbitrary upstairs sections of the actual pulled twist come from a form
of the same degree once the actual local pullback comparison on a basis
has been verified. The original plane theorem alone did not give this. -/
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalPullbackHomogeneousSurjectivity

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalTwistPullbackBasisDescent

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_pulledHomogeneous_surjective_from_actual_local_comparison
    {K : Type u} [Field K] {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (D : ℕ)
    {ι : Type v} (U : ι → (originalPlane K).Opens)
    (hBasis : Opens.IsBasis (Set.range U))
    (hLocal : ∀ i, Function.Bijective (pullAt π D (U i))) :
    Function.Surjective (fun F : grade K D => pulledHomogeneous π D F.val F.property) :=
  (original_pullAtTop_bijective_from_basis π D U hBasis hLocal).2.comp
    (EPIFoundationA.OriginalPolynomialTwisting.globalToTwistingSheaf_surjective K D)

end EPIPaperI.OriginalPullbackHomogeneousSurjectivity
