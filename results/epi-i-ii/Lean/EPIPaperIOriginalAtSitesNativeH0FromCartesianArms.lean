import EPIPaperIOriginalAtSitesNativeH0Surjectivity
import EPIPaperIOriginalH0FromCartesianMarkedArms

/-! The same native kernel map as the independently verified injection;
no ambient surjectivity or basis is assumed. The actual geometric arms
and the comparison with the given upstairs ideal remain explicit. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalAtSitesNativeH0FromCartesianArms

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalChartZeroAffineReesConsumer EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites EPIPaperI.OriginalReverseH0NativeKernel

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

open EPIPaperI.OriginalH0FromCartesianMarkedArms
open EPIPaperI.OriginalAtSitesNativeH0Surjectivity

theorem original_atSites_to_native_H0_bijective_from_named_cartesian_arms
    {K : Type u} [Field K] {Y : Scheme.{u}}
    (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData)
    (a b : Fin 10 → K) (n : Fin 10 → ℕ)
    (I : (originalPlane K).IdealSheafData)
    (hCenter : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker)
    (j : affineRees (fun i => (a i, b i)) ⟶ Y)
    (hLeft : IsPullback (affineπ (fun i => (a i, b i)) ≫ (originalX₀ChartIso K).inv)
      j (originalOpen K).ι π)
    (k : (show (originalPlane K).Opens from I.support.compl).toScheme ⟶ Y)
    (hRight : IsPullback (𝟙 (show (originalPlane K).Opens from I.support.compl).toScheme) k (show (originalPlane K).Opens from I.support.compl).ι π)
    (e : (preimage₀ π).toScheme ≅ affineRees (fun i => (a i, b i)))
    (hπ : affineIntoOriginal π (fun i => (a i, b i)) e ≫ π =
      affineπ (fun i => (a i, b i)) ≫ parameterization K)
    (hI : IdealImageCompatibility π (fun i => (a i, b i)) e n J)
    (hp : Function.Injective (fun i => (a i, b i)))
    (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y))
    (D : ℕ) :
    Function.Bijective
      (originalAtSites_to_native_H0 π J (fun i => (a i, b i)) n e hπ hI hp hW D) :=
  original_atSites_to_native_H0_bijective_of_homogeneous_surjectivity
    π J (fun i => (a i, b i)) n e hπ hI hp hW D
    (original_pulledHomogeneous_surjective_from_named_cartesian_arms π a b I hCenter j hLeft k hRight D)

end EPIPaperI.OriginalAtSitesNativeH0FromCartesianArms
