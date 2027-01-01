import EPIPaperIOriginalAtSitesNativeH0FromCartesianArms
import EPIPaperIOriginalNamedWeightedIdealHandoff
import EPIPaperIOriginalX0WeightedJetIdealHandoff
import EPIPaperIOriginalX0IdealImageOfComap

/-! Assemble the exact native section kernel for the named fibre ideal,
on the same original blow-up arrow and the same ten ordered points. The
weighted ideal and support compatibility are conclusions, not inputs.
The genuine Cartesian arms and genuine named fibre squares remain explicit. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OriginalNamedWeightedKernelAssembly

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalChartZeroAffineReesConsumer EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites EPIPaperI.OriginalReverseH0NativeKernel

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

open EPIPaperI.OriginalCartesianMarkedArms
open EPIPaperI.OriginalAtSitesNativeH0FromCartesianArms
open EPIPaperI.OriginalNamedWeightedIdealHandoff
open EPIPaperI.OriginalX0WeightedJetIdealHandoff
open EPIPaperI.OriginalX0IdealImageOfComap
open EPIPaperI.OriginalX0WeightedSupport

theorem native_H0_jet_kernel_bijective_for_named_fibres_via_two_cartesian_arms
    {K : Type u} [Field K] {Y : Scheme.{u}}
    (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData)
    (a b : Fin 10 → K) (n : Fin 10 → ℕ) (hDistinct : Function.Injective (fun i => (a i, b i)))
    (I : (originalPlane K).IdealSheafData)
    (hI₀ : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker)
    (j : affineRees (fun i => (a i, b i)) ⟶ Y)
    (hLeft : IsPullback (affineπ (fun i => (a i, b i)) ≫ (originalX₀ChartIso K).inv)
      j (originalOpen K).ι π)
    (k : (show (originalPlane K).Opens from I.support.compl).toScheme ⟶ Y)
    (hRight : IsPullback (𝟙 (show (originalPlane K).Opens from I.support.compl).toScheme) k (show (originalPlane K).Opens from I.support.compl).ι π)
    (E : Fin 10 → Scheme.{u}) (iE : ∀ i, E i ⟶ Y)
    (rE : ∀ i, E i ⟶ Spec (CommRingCat.of K))
    (hFibres : ∀ i, IsPullback (iE i) (rE i) π (originalPointX₀ (a i) (b i)))
    (hProduct : J = ∏ i, (iE i).ker ^ n i)
    (D : ℕ) :
    ∃ (e : (preimage₀ π).toScheme ≅ affineRees (fun i => (a i, b i)))
      (hπ : affineIntoOriginal π (fun i => (a i, b i)) e ≫ π =
        affineπ (fun i => (a i, b i)) ≫ parameterization K)
      (hI : IdealImageCompatibility π (fun i => (a i, b i)) e n J)
      (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y)),
      affineIntoOriginal π (fun i => (a i, b i)) e = j ∧
      Function.Bijective
        (originalAtSites_to_native_H0 π J (fun i => (a i, b i)) n e hπ hI hDistinct hW D) := by
  let p : Fin 10 → K × K := fun i => (a i, b i)
  obtain ⟨e, hj, hπ⟩ := original_marked_chart_over_plane_from_cartesian π p j hLeft
  have hJ : J = (⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i).comap π :=
    original_named_weighted_ideal_eq_base_intersection_pullback π a b n hDistinct
      E iE rE hFibres J hProduct
  have hJX₀ : J.comap (affineIntoOriginal π p e) = EPI.MarkedCenter.sheaf n p :=
    original_chart_weighted_jet_ideal_from_Q π a b n e J hπ hJ
  have hI : IdealImageCompatibility π p e n J :=
    original_idealImageCompatibility_of_comap π p e n J hJX₀
  have hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y) :=
    original_weighted_pullback_support_in_preimage₀ π a b n J hJ
  have hEndpoint : Function.Bijective
      (originalAtSites_to_native_H0 π J p n e hπ hI hDistinct hW D) :=
    original_atSites_to_native_H0_bijective_from_named_cartesian_arms
      π J a b n I hI₀ j hLeft k hRight e hπ hI hDistinct hW D
  exact ⟨e, hπ, hI, hW, hj, hEndpoint⟩

end EPIPaperI.OriginalNamedWeightedKernelAssembly
